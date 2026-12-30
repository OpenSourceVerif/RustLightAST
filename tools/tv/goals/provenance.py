"""Recover source types and namespace assignments at the original export command."""

import argparse
import csv
import json
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from signatures import HERE, verify


def run_named(m, output, observe, ml):
    d = output / m["id"]
    d.mkdir()
    src = Path(m["adapted"])
    if verify.sha(src) != m["adapted_sha256"] or any(
        verify.sha(Path(k)) != h for k, h in m["dependencies"].items()
    ):
        raise ValueError("Source changed " + str(src))
    env = dict(
        os.environ,
        USER_HOME=str(observe / "home"),
        TV_THEORY=str(src.with_suffix("")),
        TV_OUT=str(d),
        TV_COLLECT=str(ml),
        P4_NAMES=str(d / "symbols.tsv"),
        RUST_MIN_STACK="67108864",
    )
    cmd = [
        "isabelle",
        "process",
        "-l",
        "TVP1_Named",
        "-d",
        observe,
        "-d",
        observe / "prep",
        *verify.OPTIONS,
        "-e",
        verify.COLLECT,
    ]
    with (d / "log").open("w") as log:
        subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT, env=env, check=True, timeout=480)
    entries = list(csv.reader((d / "entries.tsv").open(), delimiter="\t"))
    if [(r[4], r[5]) for r in entries] != [(r["constant"], r["type_sha1"]) for r in m["entries"]]:
        raise ValueError("Entry list changed " + m["id"])
    pkg = d / entries[0][2]
    if verify.tree(pkg) != m["package_files"]:
        raise ValueError("Export changed " + m["id"])
    print("MATCH", m["id"], len(entries), flush=True)


def named_probe(p, output, observe, jobs, select):
    output.mkdir()
    source = (HERE.parent / "Export.ML").read_text()
    anchor = "val encoded = YXML.string_of_body (Term_XML.Encode.typ T)"
    if source.count(anchor) != 1:
        raise ValueError("Incompatible export collector")
    ml = output / "Collect.ML"
    ml.write_text(
        "local\n"
        + (HERE / "decl.ML").read_text()
        + "\nin\n"
        + source.replace(
            anchor,
            anchor
            + '\n                val _ = File.append (root + Path.basic "types.tsv") (p4_source thy c)',
        )
        + "\nend;\n"
    )
    rows = [
        json.loads(f.read_text()) for f in sorted((p / "primary/manifests").glob("named*.json"))
    ]
    rows = [m for m in rows if m["status"] == "ok" and (not select or m["id"] in select)]
    if not rows:
        raise ValueError("Empty selection")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(lambda m: run_named(m, output, observe, ml), rows))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("release", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("observer", type=Path)
    ap.add_argument("--jobs", type=int, default=10)
    ap.add_argument("--only", nargs="+")
    args = ap.parse_args()
    named_probe(
        args.release.resolve(), args.out.resolve(), args.observer.resolve(), args.jobs, args.only
    )
