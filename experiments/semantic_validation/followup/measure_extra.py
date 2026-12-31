from pathlib import Path
import subprocess
import csv
import shutil
import collections

out = Path("alloc-extra")
for b in ["deep", "fields", "extra", "probes"]:
    sub = out / b
    counts = collections.defaultdict(list)
    for d, k, v in csv.reader(open(b + "/native.tsv"), delimiter="\t"):
        if v == "panic" and not (
            "Guarded_Nullary" in d
            or (
                b == "deep"
                and (d, k)
                in set(
                    tuple(r[:2])
                    for r in csv.reader(open("chunks/cases.tsv"), delimiter="\t")
                )
            )
        ):
            counts[d].append(k)
    for d, ls in counts.items():
        path = sub / "suite" / d
        shutil.copytree(Path(b) / "suite" / d, path, dirs_exist_ok=True)
        (path / "names").write_text("\n".join(ls) + "\n")
    (sub / "suite/manifest").write_text("\n".join(counts) + "\n")
    subprocess.run(["python3", "exp/measure.py", sub], check=True)
    print(
        b,
        collections.Counter(
            " ".join(x[2].split()[:3])
            for x in csv.reader(open(sub / "allocation.tsv"), delimiter="\t")
        ),
    )
