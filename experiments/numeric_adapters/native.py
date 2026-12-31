"""Run the locked P1 libraries on a deterministic numeric test grid."""
import csv
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "tv"))
from verify import tree, identity, sha

source = Path(sys.argv[1]).resolve()
dest = Path(sys.argv[2]).resolve()
dest.mkdir()
ledger = source / "primary/ledger/packages.tsv"
small = [0, 1, 2, 3, 7, 12, 31]
i = 2**127
nats = small + [2**32 - 1, 2**32, i // 2, i - 1, i, i + 1, 2*i - 2, 2*i - 1]
signed = sorted({-i, -i+1, i-1, i-2, -i//2, i//2, i//2-1, -i//2-1}
                | set(range(-12, 13)))
larger = [2**130, 2**160, 2**257 + 9]
profiles = ("peano", "bigint", "u128")
index = {}
with ledger.open() as f:
    rows = list(csv.DictReader(f, delimiter="\t"))
with (dest/"grid.tsv").open("w") as out:
    def case(op, x, y=0, z=0):
        key = len(index)
        index[key] = (profile,op,x,y,z)
        print(key,profile,op,x,y,z,sep="\t",file=out)
    for profile in profiles:
        unsigned = small if profile == "peano" else nats + (larger if profile == "bigint" else [])
        for x in small:
            case("count",x)
        for x,y in itertools.product(unsigned,repeat=2):
            case("delta",x,y)
            case("less",x,y)
            for z in unsigned:
                case("branch",x,y,z)
        if profile == "peano":
            continue
        for x in unsigned:
            case("signed",x)
            if profile == "u128":
                for op in ("ulow","bits","amount"):
                    case(op,x)
            for y in unsigned:
                for op in ("nadd","nmul","nsub"):
                    case(op,x,y)
                if profile == "u128":
                    case("unsigned",x,y)
        ints = signed if profile == "u128" else signed + larger + [-v for v in larger]
        for x in ints:
            for op in ("neg","double","abs","nat","proj"):
                case(op,x)
            if profile == "bigint":
                for op in ("intneg","not","intnot","lit","litnat"):
                    case(op,x)
            else:
                case("low",x)
            for y in ints:
                for op in ("add","sub","mul","mag"):
                    case(op,x,y)
                if profile == "bigint":
                    for op in ("intadd","intsub","intmul","and","or","xor","intand","intor","intxor"):
                        case(op,x,y)
                else:
                    case("floor",x,y)
print(len(index),"cases per stage",flush=True)
manifest=[]
for stage in ("1","2"):
    results = {}
    for profile in profiles:
        for runtime in ([False,True] if profile == "u128" else [False]):
            unit = "ArithmeticChecked128_Test" if runtime else "ArithmeticPeano_Test"
            row, = [r for r in rows if (r["theory"],r["stage"],r["adapter"]) == (unit,stage,profile)]
            orig = Path(row["package"])
            pkg = dest / (profile+"-"+stage+("-runtime" if runtime else "-generated"))
            def verify(p):
                assert identity(dict(src=tree(p/"src"),manifest=sha(p/"Cargo.toml")))==row["digest"]
                assert sha(p/"Cargo.lock")==row["lock"]
            verify(orig)
            pkg.mkdir()
            for fn in ("Cargo.lock","Cargo.toml"):
                shutil.copy2(orig/fn,pkg/fn)
            shutil.copytree(orig/"src",pkg/"src")
            verify(pkg)
            assert not (pkg/"src/main.rs").exists()
            shutil.copy2(here/"driver.rs",pkg/"src/main.rs")
            cfg=["--cfg",'profile="'+profile+'"']
            if stage=="2":
                cfg += ["--cfg","stage2"]
            if runtime:
                cfg += ["--cfg","runtime_only"]
            cmd=["cargo","rustc","--offline","--locked","--release","--bin","isabelle_exported","--",*cfg]
            env=dict(os.environ, CARGO_TARGET_DIR=str(pkg/"target"))
            with (pkg/"compile.log").open("w") as log:
                subprocess.run(cmd,cwd=pkg,stdout=log,stderr=subprocess.STDOUT,check=True,env=env,timeout=480)
            inputs={}
            for key,(p,op,x,y,z) in index.items():
                if p!=profile:
                    continue
                if p=="u128" and (op in ("count","branch","delta","less"))==runtime:
                    continue
                inputs[key] = "\t".join(map(str,(key,op,x,y,z)))+"\n"
            (pkg/"input.tsv").write_text("".join(inputs.values()))
            with (pkg/"input.tsv").open() as ins,(pkg/"output.tsv").open("w") as out,(pkg/"stderr").open("w") as err:
                subprocess.run([pkg/"target/release/isabelle_exported"],cwd=pkg,stdin=ins,stdout=out,
                               stderr=err,check=True,timeout=60)
            answers=(pkg/"output.tsv").read_text().splitlines()
            assert len(answers)==len(inputs)
            for key,line in zip(inputs,answers):
                k,s = line.split("\t")
                assert int(k)==key and key not in results
                results[key]=s
            assert tree(orig/"src")=={k:v for k,v in tree(pkg/"src").items() if k!="main.rs"}
            assert sha(pkg/"Cargo.lock")==row["lock"]
            manifest.append(dict(package=str(orig),digest=row["digest"],lock=row["lock"],
                                 test=pkg.name,command=cmd,tests=len(answers),output=sha(pkg/"output.tsv")))
            print(pkg.name,len(answers),"OK",flush=True)
    assert results.keys()==index.keys()
    (dest/("stage"+stage+".tsv")).write_text("".join(f"{k}\t{results[k]}\n" for k in index))
assert (dest/"stage1.tsv").read_bytes()==(dest/"stage2.tsv").read_bytes()
(dest/"inputs.json").write_text(json.dumps(manifest,indent=2)+"\n")
