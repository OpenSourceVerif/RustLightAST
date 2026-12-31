"""Exercise the ordinary call boundary on the unchanged native numeric grid."""
from collections import Counter, defaultdict
import csv
import json
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parents[1]
native, dest = [Path(x).resolve() for x in sys.argv[1:]]
dest.mkdir()
packages = {r["test"]: r["package"] for r in json.loads((native/"inputs.json").read_text())}
grid = list(csv.reader((native/"grid.tsv").open(), delimiter="\t"))
assert len(grid) == len({row[0] for row in grid}) == 38523
generated = dict(branch="peano_branch", count="peano_count", less="peano_compare", delta="peano_delta")
runtime = {
    "bigint": dict(mag="divmod_abs", abs="abs_integer", double="duplicate", nat="nat_of_integer",
                   signed="integer_of_nat", proj="integer_of_int"),
    "u128": dict(mag="magnitudes", abs="absolute", bits="from_bits", floor="floor", amount="amount",
                 nat="natural", signed="signed", double="double", unsigned="unsigned", low="low", ulow="unsigned_low"),
}
ops = dict(add="+", sub="-", mul="*", neg="-", **{"and": "&", "or": "|"}, xor="^", **{"not": "!"})
probes = defaultdict(dict)
calls = defaultdict(list)
meta = {row[0]: row[1:3] for row in grid}


def probe(profile, op, x):
    """Use Rust expressions only for operations performed by the native driver."""
    module = "crate::Rust_Source_BigInt::"
    name = "probe_" + op
    if op in ("lit", "litnat"):
        name += "_" + ("m" if int(x) < 0 else "p") + str(abs(int(x)))
        ty = module + ("Integer" if op == "lit" else "Nat")
        z = int(x)
        sign = "Plus" if z > 0 else "Minus" if z < 0 else "NoSign"
        data = list(abs(z).to_bytes(max(1, (z.bit_length()+7)//8), "big"))
        expr = (f"{ty}::from_bigint(num_bigint::BigInt::from_bytes_be("
                f"num_bigint::Sign::{sign}, &{data}))")
        arity = 0
    elif profile == "u128" and op == "proj":
        ty, arity = "i128", 1
        expr = "crate::Rust_Numbers::integer_of_int(crate::Rust_Numbers::Int(x))"
    else:
        prefix = "int" if op.startswith("int") else "n" if op in ("nadd","nmul","nsub") else ""
        base = op[len(prefix):]
        token = ops[base]
        arity = 1 if base in ("neg","not") else 2
        if profile == "bigint":
            ty = module + {"int":"Int", "n":"Nat", "":"Integer"}[prefix]
            expr = token+"x" if arity == 1 else f"x {token} y"
        else:
            ty = "u128" if prefix else "i128"
            expr = "x.saturating_sub(y)" if op == "nsub" else (
                f"x.checked_{base}({'y' if arity == 2 else ''}).unwrap()")
    params = ", ".join(f"{arg}: {ty}" for arg in "xy"[:arity])
    probes[profile][name] = f"pub fn {name}({params}) -> {ty} {{ {expr} }}\n"
    return name, arity


for key, profile, op, x, y, z in grid:
    if op in generated:
        group, module, name = "generated", "ArithmeticPeano_Test", generated[op]
        nargs = 3 if op == "branch" else 1 if op == "count" else 2
    elif op in runtime[profile]:
        group = "runtime"
        module = "Rust_Source_BigInt" if profile == "bigint" else "Rust_Numbers"
        name, nargs = runtime[profile][op], 2 if op in ("floor","mag","unsigned") else 1
    else:
        group, module = "probe", "CallProbe"
        name, nargs = probe(profile, op, x)
    calls[profile,group].append("\t".join([key,module,name]+[x,y,z][:nargs]))

with (dest/"jobs.tsv").open("w") as jobs:
    for (profile,group), rows in calls.items():
        file = dest/f"{profile}-{group}.tsv"
        file.write_text("\n".join(rows)+"\n")
        source = "-"
        if group == "probe":
            source = dest/f"{profile}.rs"
            source.write_text("".join(probes[profile].values()))
        kind = "runtime" if profile == "u128" and group != "generated" else "generated"
        for stage in "12":
            print(stage,packages[f"{profile}-{stage}-{kind}"],source,file,sep="\t",file=jobs)

subprocess.run([os.environ.get("ISABELLE","isabelle"),"process","-d",root.parent/"Isabelle2Rust",
                "-d",root/"theories","-l","RustLight_Semantics","-o","threads=4",
                "-o","quick_and_dirty=false","-T","General_Calls"],cwd=here,check=True,
               env=dict(os.environ,GENERAL_DIR=str(dest)))

expected = {}
for stage in "12":
    for key, value in csv.reader((native/f"stage{stage}.tsv").open(), delimiter="\t"):
        assert (stage,key) not in expected
        expected[stage,key] = value
assert expected.keys() == {(s,k) for s in "12" for k in meta}
observed, stats = set(), Counter()
with (dest/"errors.tsv").open("w") as out:
    for stage, key, value in csv.reader((dest/"results.tsv").open(), delimiter="\t"):
        assert (stage,key) not in observed
        observed.add((stage,key))
        profile, op = meta[key]
        if value != expected[stage,key]:
            print(stage,key,profile,op,value,expected[stage,key],sep="\t",file=out)
        stats[stage,profile,op,value.split()[0]] += 1
with (dest/"summary.tsv").open("w") as out:
    print("stage","profile","operation","outcome","count",sep="\t",file=out)
    for k,v in sorted(stats.items()):
        print(*k,v,sep="\t",file=out)
print("calls",len(observed),"panics",sum(n for k,n in stats.items() if k[-1]=="panic"))
assert observed == expected.keys() and (dest/"errors.tsv").stat().st_size == 0
