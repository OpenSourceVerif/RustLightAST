"""Run each package pair in a fresh Isabelle process and preserve certified raw terms."""

import argparse
import gzip
import hashlib
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from inventory import lines
from plan import setup, tool_lock
from signatures import AST, HERE, require

DRIVER = (
    'Context.setmp_generic_context (SOME (Context.Theory (Thy_Info.get_theory "Draft.P4_Goals"))) '
    '(ML_Context.eval_source ML_Compiler.flags) (Input.string "TV_Goals.run ()")'
)


def run(session, base, job):
    record, heap = job
    d = base / record
    (d / "jobs").write_text(record + "\n")
    cmd = [
        "isabelle",
        "process",
        "-d",
        AST.parent / "Isabelle2Rust",
        "-d",
        AST / "theories",
        "-d",
        session,
        "-l",
        heap,
        "-o",
        "threads=2",
        "-o",
        "quick_and_dirty=false",
        "-o",
        "parallel_proofs=0",
        "-T",
        "P4_Goals",
        "-e",
        DRIVER,
    ]
    with (d / "log").open("w") as log:
        subprocess.run(
            cmd,
            cwd=HERE,
            env=dict(os.environ, USER_HOME=str(session / "home"), P4_WORK=str(d)),
            stdout=log,
            stderr=subprocess.STDOUT,
            check=True,
            timeout=1800,
        )
    total = 0
    for k in "12":
        tasks = [r[:4] for r in lines(d / (k + ".entries"))]
        result = list(lines(d / (k + ".results")))
        require([r[:4] for r in result] == tasks, record)
        for ordinal, c, sha, name, code, *hashes in result:
            if code != "generated":
                require(hashes == ["", "", ""], record)
                continue
            total += 1
            require(len(hashes) == 3, record)
            for tag, h in zip("RTS", hashes):
                f = d / f"{k}.{ordinal}.{tag}.yxml"
                data = f.read_bytes()
                require(hashlib.sha1(data).hexdigest() == h, f)
                packed = gzip.compress(data, compresslevel=2, mtime=0)
                require(gzip.decompress(packed) == data, f)
                f.with_suffix(".yxml.gz").write_bytes(packed)
                f.unlink()
    print("DONE", record, total, flush=True)


def main(args):
    base = args.out.resolve()
    base.mkdir()
    (base / "contract.lock").write_text(tool_lock())
    session = args.session.resolve()
    jobs = setup(args.release, args.links, args.targets, args.named, args.hol, base, args.only)
    require(jobs and (not args.only or len(jobs) == len(set(args.only))), "unknown record")
    errors = []

    def compute(job):
        try:
            run(session, base, job)
        except Exception as exception:
            errors.append(job[0])
            print("FAIL", job[0], repr(exception), flush=True)

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(compute, jobs))
    require(not errors, sorted(errors))
    print("Pairs", len(jobs))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("release", "links", "targets", "named", "hol", "session", "out"):
        ap.add_argument(arg, type=Path)
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--only", nargs="+")
    main(ap.parse_args())
