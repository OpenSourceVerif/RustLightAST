"""Check each original term in a fresh package context and open R/T/S once."""

import argparse
import csv
import gzip
import hashlib
import os
import subprocess
import sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "goals"))
from bundle import components, encode, records  # noqa: E402
from plan import tool_lock  # noqa: E402
from signatures import AST, read, require  # noqa: E402

DRIVER = (
    'Context.setmp_generic_context (SOME (Context.Theory (Thy_Info.get_theory "P5Replay.TV_Replay"))) '
    '(ML_Context.eval_source ML_Compiler.flags) (Input.string (File.read (Path.explode "replay.ML")))'
)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def unpack(src, dst, tasks):
    expected = {}
    seen = set()
    for stage in "12":
        key, _ = (src / (stage + ".package")).read_text().rstrip().split("\t")
        manifest = []
        for row, tree in records(src, stage):
            ordinal, constant, sha, name, profile, *hashes = row
            pair = (stage, ordinal)
            require(tree and pair not in seen, row)
            seen.add(pair)
            task = tasks[pair]
            require(
                [task[k] for k in ("constant", "type_sha1", "actual", "reason", "key")]
                == [constant, sha, name, profile, key], row
            )
            line = encode(tree)
            require(digest(line.encode()) == task["scope_sha256"], row)
            manifest.append(line)
            for tag, h in zip(components(profile), hashes):
                f = f"{stage}.{ordinal}.{tag}.yxml"
                data = gzip.decompress((src / (f + ".gz")).read_bytes())
                require(hashlib.sha1(data).hexdigest() == h, f)
                require(digest(data) == task[tag + "_sha256"], f)
                (dst / f).write_bytes(data)
                expected[stage, ordinal, tag] = (profile, h)
        require((src / (stage + ".scope.jsonl")).read_text() == "".join(manifest), src)
    require(seen == set(tasks), src)
    return expected


def run(a, record, tasks):
    src = a.p4 / "verified" / record
    dst = a.out / record
    dst.mkdir()
    expected = unpack(src, dst, tasks)
    heap = "P1Hol" if (src / "context.tsv").read_text().strip().endswith("\thol") else "P4Named"
    cmd = [
        "isabelle", "process", "-d", AST.parent / "Isabelle2Rust", "-d", AST / "theories",
        "-d", a.session, "-l", heap, "-o", "threads=2", "-o", "quick_and_dirty=false",
        "-o", "parallel_proofs=0", "-e", DRIVER,
    ]
    with (dst / "log").open("w") as log:
        subprocess.run(
            cmd, cwd=HERE, env=dict(os.environ, P5_INPUT=str(src), P5_WORK=str(dst)),
            stdout=log, stderr=subprocess.STDOUT, timeout=1800, check=True,
        )
    stats = Counter()
    with (dst / "checked.tsv").open() as stream:
        for stage, ordinal, profile, tag, h, rule, n in csv.reader(stream, delimiter="\t"):
            require(expected.pop((stage, ordinal, tag)) == (profile, h), record)
            if rule == "sort_boundary":
                require(n and n != "-", record)
            elif tag in "RTS":
                require(rule != "-" and int(n) > 0, record)
            else:
                require(rule == n == "-", record)
            stats[stage, profile, tag, rule, n] += 1
    require(not expected, record)
    print("OK", record, len(tasks), sum(stats.values()), flush=True)
    return stats


def main(a):
    a.out.mkdir()
    lock = tool_lock()
    require(lock == (a.p4 / "verified/contract.lock").read_text(), "P4 generator mismatch")
    tasks = defaultdict(dict)
    rejected = []
    for r in read(a.p4 / "audit/requests.tsv"):
        require(r["contract_sha256"] == digest(lock.encode()), r["record"])
        rec = r["record"]
        require(rec == Path(rec).name and rec not in ("", ".", ".."), rec)
        if r["reason"] == "export_failed":
            rejected.append(r)
            continue
        pair = (r["stage"], r["ordinal"])
        require(pair not in tasks[rec], rec)
        tasks[rec][pair] = r
    require(set(tasks) == {d.name for d in (a.p4 / "verified").iterdir() if d.is_dir()}, "records")
    require(rejected == read(a.p4 / "audit/unsupported.tsv"), "unexpected omissions")
    jobs = a.only or sorted(tasks)
    require(jobs and len(jobs) == len(set(jobs)) and set(jobs) <= set(tasks), jobs)

    def check(name):
        try:
            return run(a, name, tasks[name])
        except Exception as exc:
            print("FAIL", name, repr(exc), flush=True)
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
        print("stage\tprofile\ttag\trule\tpremises_or_invalid_constants\tcount", file=stream)
        for key, n in sorted(total.items()):
            print(*key, n, sep="\t", file=stream)
    opened = sum(n for (_, _, tag, rule, _), n in total.items() if tag in "RTS" and rule != "sort_boundary")
    blocked = sum(n for (_, _, tag, rule, _), n in total.items() if tag in "RTS" and rule == "sort_boundary")
    require(opened + blocked == 3 * sum(len(tasks[j]) for j in jobs), opened)
    print("Pairs", len(jobs), "terms", sum(total.values()), "open judgments", opened, "blocked judgments", blocked)
    print("Export rejections in original ledger", len(rejected))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("p4", "session", "out"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--only", nargs="+")
    main(parser.parse_args())
