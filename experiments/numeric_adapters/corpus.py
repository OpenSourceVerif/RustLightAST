"""Audit the three primary P1 library profiles. Never count original controls."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import csv
import os
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = here.parents[1]
sys.path.insert(0, str(here.parent / "tv"))
from verify import sha, tree, identity

p1, p2, out = (Path(x).resolve() for x in sys.argv[1:4])
jobs = int(sys.argv[4]) if len(sys.argv) > 4 else 8
out.mkdir()
assert 0 < jobs <= 32


def read(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def write(path, rows):
    with path.open("w") as f:
        wr = csv.DictWriter(f, fieldnames=rows[0].keys(), delimiter="\t", lineterminator="\n")
        wr.writeheader()
        wr.writerows(rows)


base = read(p1 / "primary/ledger/packages.tsv")
prev = {(r["record"], r["stage"]): r for r in read(p2 / "regression/vs_impl.tsv")}
work = {}
records = []
for r in base:
    p, s = r["adapter"], r["stage"]
    if p == "original" or r["status"] != "built":
        continue
    assert p in {"peano", "bigint", "u128"}
    path = Path(r["package"])
    src = path / "src"
    assert identity(dict(src=tree(src), manifest=sha(path / "Cargo.toml"))) == r["digest"]
    assert sha(path / "Cargo.lock") == r["lock"]
    libs = sorted(s.name for s in src.glob("Rust_*.rs"))
    assert libs == {"peano": [], "bigint": ["Rust_Source_BigInt.rs"],
                    "u128": ["Rust_Numbers.rs"]}[p]
    dependencies = re.findall(r'name = "(num-[^"]+)"\nversion = "([^"]+)"',
                              (path / "Cargo.lock").read_text())
    assert dependencies == ([("num-bigint", "0.4.6"), ("num-integer", "0.1.46"),
                             ("num-traits", "0.2.19")] if p == "bigint" else [])
    key = r["digest"] + "-" + r["lock"]
    work[key] = path
    records.append(dict(profile=p, stage=s, record=r["record"], key=key, source=str(path),
                        runtime=libs[0] if libs else "", sha256=sha(src / libs[0]) if libs else "",
                        deps=",".join(k+"="+v for k,v in dependencies)))
assert len(records) == 786 and len(work) == 780
for p in ("bigint", "u128"):
    assert len({r["sha256"] for r in records if r["profile"] == p}) == 1
write(out/"inputs.tsv", records)


def check(n):
    batch = out / str(n)
    batch.mkdir()
    entries = sorted(work.items())[n::jobs]
    (batch/"jobs.tsv").write_text("".join(f"{k}\t{path}\n" for k,path in entries))
    result = batch/"out.tsv"
    env = dict(os.environ, LIBRARY_JOBS=str(batch/"jobs.tsv"), LIBRARY_OUT=str(result))
    cmd = [env.get("ISABELLE","isabelle"), "process", "-d", repo.parent/"Isabelle2Rust",
           "-d", repo/"theories", "-l", "RustLight_Semantics", "-o", "threads=2",
           "-o", "quick_and_dirty=false", "-T", "Library_Check"]
    with (batch/"build.log").open("w") as log:
        subprocess.run(cmd, cwd=here, env=env, stdout=log, stderr=subprocess.STDOUT,
                       check=True, timeout=1800)
    with result.open() as f:
        rows = list(csv.reader(f,delimiter="\t"))
    assert [r[0] for r in rows] == [key for key,_ in entries]
    print("batch",n,len(rows),flush=True)
    return rows


with ThreadPoolExecutor(max_workers=jobs) as pool:
    results = {key: (a,b,c) for chunk in pool.map(check,range(jobs)) for key,a,b,c in chunk}
assert results.keys() == work.keys()
seen = {}
for row in records:
    strict, library, disabled = results[row["key"]]
    z = prev[row["record"],row["stage"]]
    old = ("parse_failed" if z["after"] != "true" else
           "defined" if z["definitions"] == "true" else "definitions_failed")
    assert (strict == "parse_failed") == (old == "parse_failed"), (row["record"], strict, old)
    assert old != "defined" or strict == "defined"
    assert disabled or strict == library
    row.update(strict=strict, library=library, disabled=disabled)
    seen[row["key"]] = row
write(out/"audit.tsv", records)
for s in ("1", "2"):
    stage = [r for r in seen.values() if r["stage"] == s]
    print("stage",s,"unique main profiles",len(stage),Counter(r["profile"] for r in stage))
    for kind in ("strict","library"):
        print(kind,Counter(r[kind] for r in stage))
    print("disabled test file(s)",sum(bool(r["disabled"]) for r in stage))
    print("library transitions",Counter((r["strict"],r["library"]) for r in stage))
    assert len(stage) == 390
    assert sum(r["strict"] == "parse_failed" for r in stage) == 3
    assert all(r["library"] == "defined" for r in stage)
print("P2 strict parse results unchanged. All three primary library profiles checked.")
