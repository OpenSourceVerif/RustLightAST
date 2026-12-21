"""Run the exported Rust evaluator and Isabelle/ML on identical per-batch sources."""

import shutil
import argparse
import concurrent.futures
import os
import subprocess
import time
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("dest", type=Path)
p.add_argument("binary", type=Path)
p.add_argument("--fuel", type=int, default=512)
p.add_argument("--model-timeout", type=int, default=7200)
p.add_argument("--jobs", type=int, default=4)
p.add_argument("--split", type=int, default=3)
p.add_argument("--engine", choices=["both", "ml", "rust"], default="both")
args = p.parse_args()
out = args.dest.resolve()
root = Path(os.environ["TKROOT"])
batches = (out / "suite/manifest").read_text().splitlines()
assert len(set(batches)) == len(batches) > 0
assert args.fuel >= 0 and args.jobs > 0 and args.split > 0
rust = out / "rust"
rust.mkdir(exist_ok=True)


def groups(d):
    src = out / "suite" / d
    # Expensive calls can run independently. Each fragment sees the same .rs
    # files; only the list of entry names is split, preserving order.
    if "Produced_Container_Argument_Test" not in d:
        return [(d, src, d)]
    names = (src / "names").read_text().splitlines()
    cuts = sorted(
        {0, len(names)}
        | {
            j
            for i, k in enumerate(names)
            if k.endswith("_tuple_values")
            for j in (i, i + 1)
        }
    )
    shards = []
    for i, (a, b) in enumerate(zip(cuts, cuts[1:])):
        dest = rust / str(i) / d
        shutil.copytree(src, dest, dirs_exist_ok=True)
        (dest / "names").write_text("".join(k + "\n" for k in names[a:b]))
        shards.append((d, dest, f"{d}.{i}"))
    return shards


def generated(d, source, stem):
    t = time.monotonic()
    with (
        (rust / (stem + ".log")).open("wb") as err,
        (rust / (stem + ".tsv")).open("wb") as f,
    ):
        try:
            r = subprocess.run(
                [args.binary.resolve(), source, str(args.fuel)],
                stderr=err,
                stdout=f,
                timeout=args.model_timeout,
            )
            code = r.returncode
        except subprocess.TimeoutExpired:
            code = "host_timeout"
    print(d, code, round(time.monotonic() - t, 2), flush=True)
    if code != 0:
        raise RuntimeError((d, code))


def ml(i):
    here = out / f"ml{i}"
    here.mkdir(exist_ok=True)
    names = batches[i :: args.split]
    (here / "manifest").write_text("\n".join(names) + "\n")
    if not (here / "suite").exists():
        (here / "suite").symlink_to(out / "suite")
    src = (
        root / "RustLightAST/experiments/semantic_validation/Compare.thy"
    ).read_text()
    assert src.count("@{code validate_batch}") == 1
    src = src.replace("@{code validate_batch}", "@{code validate_closed}")
    assert '"suite/manifest"' in src and "run 512 files" in src
    (here / "Compare.thy").write_text(
        src.replace('"suite/manifest"', '"manifest"').replace(
            "run 512 files", f"run {args.fuel} files"
        )
    )
    with (here / "log").open("wb") as log:
        subprocess.run(
            [
                "isabelle",
                "process",
                "-l",
                "RustLight_Semantics",
                "-d",
                root / "Isabelle2Rust",
                "-d",
                root / "RustLightAST/theories",
                "-o",
                "quick_and_dirty=false",
                "-o",
                "threads=3",
                "-T",
                "Compare",
            ],
            cwd=here,
            stdout=log,
            stderr=subprocess.STDOUT,
            check=True,
            timeout=args.model_timeout,
        )


with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs + args.split) as pool:
    tasks = []
    if args.engine != "rust":
        tasks.extend(pool.submit(ml, i) for i in range(args.split))
    if args.engine != "ml":
        work = [g for d in batches for g in groups(d)]
        tasks.extend(
            pool.submit(generated, *row)
            for row in sorted(
                work, key=lambda x: "Produced_Container_Argument_Test" not in x[0]
            )
        )
    for t in tasks:
        t.result()
if args.engine != "rust":
    (out / "ml.tsv").write_bytes(
        b"".join((out / f"ml{i}/formal.tsv").read_bytes() for i in range(args.split))
    )
if args.engine != "ml":
    (out / "rust.tsv").write_bytes(
        b"".join((rust / (d + ".tsv")).read_bytes() for _, _, d in work)
    )
