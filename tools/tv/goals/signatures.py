"""Read the paired build receipts and obtain signatures from the RustLight library view."""

import csv
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
AST = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
import verify  # noqa: E402  (adjacent TV driver)


def read(file):
    with file.open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def require(b, what):
    if not b:
        raise ValueError(what)


def packages(release):
    primary = release / "primary"
    index = json.loads((primary / "index.json").read_text())
    seen = {}
    for row in read(primary / "ledger/packages.tsv"):
        record = row["record"]
        source = primary / "manifests" / (record + ".json")
        saved = index[record]
        require(verify.sha(source) == saved["record_sha256"], record)
        if row["status"] != "built":
            require(not saved["pair"] and not row["package"], record)
            continue
        folder = primary / "pairs" / saved["pair"]
        pair = json.loads((folder / "receipt.json").read_text())
        item = pair[row["stage"]]
        pkg = Path(row["package"]).resolve()
        require(
            pkg == Path(item["package"]).resolve() and pkg.is_relative_to(folder.resolve()), pkg
        )
        require(pair["opt_exit"] == item["exit"] == 0 and item["status"] == "built", pkg)
        require((item["digest"], item["lock"]) == (row["digest"], row["lock"]), pkg)
        key = row["digest"] + "-" + row["lock"]
        if pkg not in seen:
            digest = verify.identity(
                dict(src=verify.tree(pkg / "src"), manifest=verify.sha(pkg / "Cargo.toml"))
            )
            seen[pkg] = digest + "-" + verify.sha(pkg / "Cargo.lock")
        require(seen[pkg] == key, pkg)
        yield row, key, pkg


def extract(release, output, workers):
    jobs = {}
    output.mkdir()
    for row, key, pkg in packages(release):
        jobs[key] = pkg

    def worker(i):
        d = output / str(i)
        d.mkdir()
        batch = sorted(jobs.items())[i::workers]
        (d / "in.tsv").write_text("".join(f"{k}\t{p}\n" for k, p in batch))
        cmd = [
            "isabelle",
            "process",
            "-d",
            AST.parent / "Isabelle2Rust",
            "-d",
            AST / "theories",
            "-l",
            "RustLight_Semantics",
            "-o",
            "threads=2",
            "-o",
            "quick_and_dirty=false",
            "-T",
            "Signatures",
        ]
        with (d / "log").open("w") as log:
            subprocess.run(
                cmd,
                env=dict(os.environ, P4_WORK=str(d)),
                cwd=HERE,
                stdout=log,
                stderr=subprocess.STDOUT,
                check=True,
                timeout=1800,
            )
        result = (d / "signatures.tsv").read_text()
        from collections import Counter

        counts = Counter(s.split("\t", 1)[0] for s in result.splitlines())
        receipts = [s.split("\t") for s in (d / "receipts.tsv").read_text().splitlines()]
        require(
            [r[0] for r in receipts] == [k for k, _ in batch]
            and all(counts.pop(k, 0) == int(n) for k, _, n in receipts)
            and not counts,
            d,
        )
        print(i, len(batch), flush=True)
        return result

    with ThreadPoolExecutor(max_workers=workers) as pool:
        rows = "".join(pool.map(worker, range(workers)))
    (output / "signatures.tsv").write_text(rows)
    (output / "receipts.tsv").write_text(
        "".join((output / str(i) / "receipts.tsv").read_text() for i in range(workers))
    )
    (output / "variants.tsv").write_text(
        "".join((output / str(i) / "variants.tsv").read_text() for i in range(workers))
    )
    print("Packages", len(jobs), "declarations", len(rows.splitlines()))


if __name__ == "__main__":
    release, output, workers = sys.argv[1:]
    extract(Path(release).resolve(), Path(output).resolve(), int(workers))
