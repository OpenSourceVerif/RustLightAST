"""Require one matching Rust and RustLight observation for each stage."""
import csv
from pathlib import Path
import sys

root = Path(sys.argv[1])
observations = {}
with (root / "report.tsv").open() as log:
    for row in csv.DictReader(log, delimiter="\t"):
        package, stage = row["crate"].rsplit("_", 1)
        key = (package, row["entry"])
        pair = observations.setdefault(key, {})
        if stage not in ("s1", "s2") or stage in pair:
            raise SystemExit(f"Invalid stage for {row}")
        if (row["rustc"] != row["rustlight"] or row["status"] not in ("return", "panic")
                or (row["status"] == "return" and row["clean"] != "true")):
            raise SystemExit(f"Invalid observation for {row}")
        pair[stage] = row["rustc"]
if not observations:
    raise SystemExit("No pairs")
with (root / "pairs.tsv").open("w") as log:
    for (package, entry), pair in observations.items():
        if len(pair) != 2 or pair["s1"] != pair["s2"]:
            raise SystemExit(f"Unmatched observations for {package} {entry} {pair}")
        print(package, entry, pair["s1"], sep="\t", file=log)
print(len(observations), "matching stage pairs")
