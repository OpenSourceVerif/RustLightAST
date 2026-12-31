"""Supplement the fixed grid with real Unit and HOL boundary calls."""
from pathlib import Path
import csv
import os
import shutil
import signal
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = here.parents[1]
audit, hol_jobs, dest = map(lambda p: Path(p).resolve(), sys.argv[1:])
dest.mkdir()
rows = list(csv.DictReader(audit.open(), delimiter="\t"))
hol = {(key, stage): path for key, stage, path in csv.reader(hol_jobs.open(),delimiter="\t")}
expect = []
jobs = []


def check(stage, profile, src, module, name, is_panic=False):
    key = f"{profile}-{name}"
    work = dest/f"{stage}-{key}"
    work.mkdir()
    shutil.copytree(src/"src", work/"src")
    for file in ("Cargo.toml", "Cargo.lock"):
        shutil.copy2(src/file,work/file)
    probe = "-"
    if is_panic:
        probe = work/"caller.rs"
        borrow = "&" if stage == "2" else ""
        code = ("pub fn stop() -> bool { let x = crate::HolP1::Literal::ZeroLiteral; "
                f"let _ = crate::HolP1::yot_literal({borrow}x); false }}\n")
        probe.write_text(code)
        main = code.replace("crate::", "isabelle_exported::") + """
fn main() {
    let payload = std::panic::catch_unwind(stop).expect_err("expected HOL abort");
    assert_eq!(*payload.downcast::<String>().unwrap(), "Code_Test.yot_literal");
    println!("panic");
}
"""
    else:
        main = (f"fn main() {{ let x = isabelle_exported::{module}::{name}(); "
                'println!("bool {}", u8::from(x)); }\n')
    assert not (work/"src/main.rs").exists()
    (work/"src/main.rs").write_text(main)
    with (work/"cargo.log").open("w") as out:
        result = subprocess.run(["cargo","run","--locked","--offline","--quiet"],cwd=work,
                                stdout=subprocess.PIPE,stderr=out,check=False,timeout=180,text=True)
    for path in [src/"Cargo.lock",src/"Cargo.toml",*(src/"src").glob("**/*.rs")]:
        assert path.read_bytes() == (work/path.relative_to(src)).read_bytes()
    if profile == "peano" and name == "mixed_subtraction":
        assert result.returncode == -signal.SIGABRT
        assert "stack overflow" in (work/"cargo.log").read_text()
        with (dest/"stack.tsv").open("a") as log:
            print(stage,src,module,name,result.returncode,"stack overflow",sep="\t",file=log)
        print(stage,key,"stack overflow",flush=True)
        return
    result.check_returncode()
    answer = result.stdout.strip()
    assert answer == ("panic" if is_panic else "bool 1")
    expect.append(f"{stage}\t{key}\t{answer}\n")
    tests = work/"test.tsv"
    tests.write_text(f"{key}\t{module}\t{name}\n")
    jobs.append(f"{stage}\t{src}\t{probe}\t{tests}\n")
    print(stage,key,answer,flush=True)


for stage in "12":
    for profile in ("bigint","peano","u128"):
        sources = [Path(r["source"]) for r in rows if r["stage"] == stage and r["profile"] == profile]
        def package(module):
            path, = [p for p in sources if (p/"src"/f"{module}.rs").exists()]
            return path
        source = package("ArithmeticSourceBigInt")
        check(stage, profile,source,"ArithmeticSourceBigInt","mixed_subtraction")
        if profile == "bigint":
            check(stage, profile,source,"ArithmeticSourceBigInt","check_conversions")
            check(stage, profile,package("ArithmeticDashu"),"ArithmeticDashu","check_large")
    check(stage, "peano", Path(hol["holBasef01",stage]),"CallProbe","stop",True)

(dest/"jobs.tsv").write_text("".join(jobs))
(dest/"expected.tsv").write_text("".join(expect))
subprocess.run([os.environ.get("ISABELLE","isabelle"),"process","-d",repo.parent/"Isabelle2Rust",
                "-d",repo/"theories","-l","RustLight_Semantics","-o","threads=4",
                "-o","quick_and_dirty=false","-T","General_Calls"],cwd=here,check=True,
               env=dict(os.environ,GENERAL_DIR=str(dest)))
assert (dest/"results.tsv").read_text() == "".join(expect)
subprocess.run([os.environ.get("ISABELLE","isabelle"),"process","-d",repo.parent/"Isabelle2Rust",
                "-d",repo/"theories","-l","RustLight_Semantics","-o","threads=4",
                "-o","quick_and_dirty=false","-T","Check_Recursion"],cwd=here,check=True,
               env=dict(os.environ,GENERAL_DIR=str(dest)))
print("Boundary calls agreeing",len(expect),"separate stack aborts",2)
