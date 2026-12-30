"""Replay the P4 ledger in fresh Isabelle processes, one per independent package pair."""
import hashlib
import argparse
import csv
import os
import subprocess
import sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "library"))
from replay import AST, digest, read, require, tool_lock, unpack  # noqa: E402
from signatures import verify  # noqa: E402

DRIVER = r'''
Context.setmp_generic_context (SOME (Context.Theory (Thy_Info.get_theory "P6Inputs.TV_Inputs")))
  (ML_Context.eval_source ML_Compiler.flags) (Input.string (space_implode "\n;\n"
    (map (File.read o Path.explode) ["frontend.ML","solver.ML","compose.ML","driver.ML"])))
'''


def check_package(src):
    for stage in "12":
        key, directory = (src / (stage + ".package")).read_text().rstrip().split("\t")
        pkg = Path(directory)
        data = verify.identity(dict(src=verify.tree(pkg / "src"), manifest=verify.sha(pkg / "Cargo.toml")))
        require(key == data + "-" + verify.sha(pkg / "Cargo.lock"), pkg)


def run(a, record, tasks):
    src, dst = a.p4 / "verified" / record, a.out / record
    dst.mkdir()
    check_package(src)
    expected = unpack(src, dst, tasks)
    with (dst / "holds.tsv").open("w") as stream:
        for (k, i), task in tasks.items():
            if task["dependency_review"].startswith("hold:"):
                print(k, i, sep="\t", file=stream)
    heap = "P1Hol" if (src / "context.tsv").read_text().strip().endswith("\thol") else "P4Named"
    cmd = [
        "isabelle", "process", "-d", AST.parent / "Isabelle2Rust", "-d", AST / "theories",
        "-d", a.session, "-l", heap, "-o", "threads=2", "-o", "quick_and_dirty=false",
        "-o", "parallel_proofs=0", "-e", DRIVER,
    ]
    with (dst / "log").open("w") as log:
        subprocess.run(
            cmd, cwd=HERE, env=dict(os.environ, P6_INPUT=str(src), P6_WORK=str(dst)),
            stdout=log, stderr=subprocess.STDOUT, timeout=1800, check=True,
        )
    result = Counter()
    with (dst / "checked.tsv").open() as stream:
        for k, i, profile, tag, h, status, reason, n, fingerprint in csv.reader(stream, delimiter="\t"):
            require(expected.pop((k, i, tag)) == (profile, h), record)
            require(status in {"proved", "refuted", "partial", "pending", "invalid"}, status)
            require((int(n) == 0) == (status in {"proved", "refuted"}), record)
            require(tag in "RTS" or status in {"invalid", "pending"}, record)
            f = dst / f"{k}.{i}.{tag}.state"
            if f.exists():
                require(hashlib.sha1(f.read_bytes()).hexdigest() == fingerprint, f)
            else:
                require(status in {"pending", "invalid"} and fingerprint == "-", record)
            result[k, profile, tag, status, reason] += 1
    require(not expected, record)
    print(f"OK {record} {len(tasks)} {sum(result.values())}", flush=True)
    return result


def inventory(root):
    lock = tool_lock()
    require(lock == (root / "verified/contract.lock").read_text(), "P4 generator mismatch")
    tasks = defaultdict(dict)
    rejected = []
    for r in read(root / "audit/requests.tsv"):
        require(r["contract_sha256"] == digest(lock.encode()), r["record"])
        rec = r["record"]
        require(rec == Path(rec).name and rec not in ("", ".", ".."), rec)
        if r["reason"] == "export_failed":
            rejected.append(r)
            continue
        pair = (r["stage"], r["ordinal"])
        require(pair not in tasks[rec], rec)
        tasks[rec][pair] = r
    require(set(tasks) == {d.name for d in (root / "verified").iterdir() if d.is_dir()}, "records")
    require(rejected == read(root / "audit/unsupported.tsv"), "unexpected omissions")
    return tasks


def main(a):
    a.out.mkdir()
    tasks = inventory(a.p4)
    jobs = a.only or sorted(tasks)
    require(jobs and len(jobs) == len(set(jobs)) and set(jobs) <= set(tasks), jobs)

    def check(name):
        try:
            return run(a, name, tasks[name])
        except Exception as exc:
            print(f"FAIL {name} {exc!r}", flush=True)
            return None

    total = Counter()
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        failed = []
        for name, result in zip(jobs, pool.map(check, jobs)):
            if result is None:
                failed.append(name)
            else:
                total.update(result)
    require(not failed, failed)
    with (a.out / "summary.tsv").open("w") as stream:
        print("stage\tprofile\ttag\tstatus\treason\tcount", file=stream)
        for key, n in sorted(total.items()):
            print(*key, n, sep="\t", file=stream)
    print("Pairs", len(jobs), "terms", sum(total.values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("p4", "session", "out"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--only", nargs="+")
    main(parser.parse_args())
