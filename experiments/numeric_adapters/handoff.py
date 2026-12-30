"""Join the verified package ledger to the old P1 names without remapping them."""
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
from pathlib import Path
import csv
import os
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = here.parents[1]
p1, audit, out = map(lambda p: Path(p).resolve(), sys.argv[1:])
out.mkdir()


def read(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


packages = {(r["stage"],r["record"]): r for r in read(audit)}
assert len(packages) == 786 and all(r["library"] == "defined" for r in packages.values())
jobs = {r["key"]: r["source"] for r in packages.values()}
assert len(jobs) == 780
threads = 16


def inspect(n):
    d = out/str(n)
    d.mkdir()
    work = sorted(jobs.items())[n::threads]
    (d/"in.tsv").write_text("".join(f"{key}\t{src}\n" for key,src in work))
    with (d/"log").open("w") as f:
        subprocess.run([os.environ.get("ISABELLE","isabelle"),"process","-d",repo.parent/"Isabelle2Rust",
                        "-d",repo/"theories","-l","RustLight_Semantics","-o","threads=2",
                        "-o","quick_and_dirty=false","-T","Library_Names"],cwd=here,stdout=f,
                       stderr=subprocess.STDOUT,env=dict(os.environ,NAMES=str(d)),check=True)
    rows = list(csv.reader((d/"out.tsv").open(), delimiter="\t"))
    assert [k for k,*_ in rows] == [k for k,_ in work]
    return {k:Counter(xs) for k,*xs in rows}


with ThreadPoolExecutor(max_workers=threads) as pool:
    names = {k:v for batch in pool.map(inspect,range(threads)) for k,v in batch.items()}
assert names.keys() == jobs.keys()
status = {}
for stage in "12":
    flags = {}
    with (out/f"stage{stage}.tsv").open("w") as f:
        fields = ["record","ordinal","dataset","adapter","constant","type_sha1","generic","module","name"]
        print(*fields,"key","library","direct_name","R","T","S",sep="\t",file=f)
        for t in read(p1/"primary/ledger/tasks.tsv"):
            if t["adapter"] == "original" or t["stage"] != stage:
                continue
            pkg = packages.get((stage,t["record"]))
            key, lib, direct = "-",t["status"],"unavailable"
            if pkg:
                key, lib = pkg["key"],pkg["library"]
                count = names[key][t["module"]+"::"+t["name"]]
                direct = "unique" if count == 1 else "absent" if count == 0 else "ambiguous"
            else:
                assert lib == ("export_failed" if stage == "1" else "no_stage1")
            print(*(t[k] for k in fields),key,lib,direct,"not_run","not_run","not_run",sep="\t",file=f)
            ident = (t["constant"],t["type_sha1"],t["adapter"])
            flags.setdefault(ident,set()).add(direct)
    assert len(flags)==11049
    status[stage] = {k:("unique" if "unique" in v else "+".join(sorted(v))) for k,v in flags.items()}
    print(stage, Counter(status[stage].values()))
assert status["1"].keys()==status["2"].keys()
assert len({(a,b) for a,b,c in status["1"]})==3703
with (out/"pairs.tsv").open("w") as f:
    print("constant","type_sha1","adapter","name1","name2",sep="\t",file=f)
    for key,v in sorted(status["1"].items()):
        print(*key,v,status["2"][key],sep="\t",file=f)
