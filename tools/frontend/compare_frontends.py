"""Compare AST, symbol order, rejection and printer bytes in isolated builds."""
import argparse
from pathlib import Path
import shutil
import subprocess

# Debug instrumentation is installed in disposable copies only. List storage
# may be a byte view or a cons chain. Compare its elements in order.
SUPPORT = """
impl<T: Clone + std::fmt::Debug> std::fmt::Debug for crate::Bytes::List<T> {
    fn fmt(&self, f:&mut std::fmt::Formatter<'_>)->std::fmt::Result {
        let mut list=f.debug_list();
        let mut xs=self.clone();
        while let Some(x)=xs.pop(){list.entry(&x);}
        list.finish()
    }
}
"""
PROBE = """
use isabelle_exported::{Bytes::List, RustLight::Option as Opt, parser::parse_module, printer::print_module, util::initial_symtab};
fn main(){
    std::thread::Builder::new().stack_size(256<<20).spawn(||{
        for file in std::env::args().skip(1){
            let data=std::fs::read(&file).unwrap();
            match parse_module(initial_symtab(),List::from_source(&data)){
                Opt::None=>println!("reject"),
                Opt::Some((tab,m))=>{
                    let mut bytes=print_module(tab.clone(),m.clone());
                    let mut text=Vec::new();
                    while let Some(b)=bytes.pop(){text.push(b);}
                    println!("ok {:?} {:?} {:?}",tab,m,text);
                }
            }
        }
    }).unwrap().join().unwrap();
}
"""


def run(src, dest, paths):
    shutil.copytree(src / "src", dest / "src")
    shutil.copy(src / "Cargo.toml", dest)
    split = (dest / "src/RL_Syntax.rs").exists()
    probe = PROBE
    if split:
        probe = probe.replace("parser::", "Parser::").replace("printer::", "Printer::").replace("util::", "RL_Ident::")
    for name in (["RL_Syntax", "RL_Types", "RL_Ident", "RL_Ops", "RustLight"] if split else ["ast", "runtime"]):
        path = dest / f"src/{name}.rs"
        code = path.read_text()
        if name == "runtime":
            code = code.replace("pub enum Option<", "#[derive(Debug)]\npub enum Option<")
        else:
            code = code.replace("pub enum ", "#[derive(Debug)]\npub enum ")
        path.write_text(code)
    with (dest / "src/lib.rs").open("a") as lib:
        lib.write(SUPPORT)
    (dest / "src/main.rs").write_text(probe)
    return subprocess.check_output(["cargo", "+1.94.0", "run", "--quiet", "--target-dir",
                                    dest / "target", "--manifest-path",
                                    dest / "Cargo.toml", "--", *paths]).splitlines()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ["before", "after", "work"]:
        p.add_argument(arg, type=Path)
    p.add_argument("packages", type=Path, nargs="+")
    args = p.parse_args()
    args.work.mkdir(parents=True)
    paths = [s.resolve() for folder in args.packages for s in sorted((folder / "src").rglob("*.rs"))]
    if not paths:
        raise SystemExit("no corpus")
    for i, text in enumerate([b"fn broken(", b"fn f(){let = }", b"\xff", b"fn id(a:bool)->bool{a}"]):
        path = args.work / f"probe{i}.rs"
        path.write_bytes(text)
        paths.append(path.resolve())
    a,b = [run(src,args.work / name,paths) for src,name in [(args.before,"before"),(args.after,"after")]]
    if len(a)!=len(paths) or len(b)!=len(paths) or b"reject" not in a or not a[-1].startswith(b"ok "):
        raise SystemExit("missing cases or both drivers rejected the positive control")
    for path,x,y in zip(paths,a,b):
        if x!=y:
            raise SystemExit(f"frontend mismatch at {path}")
        print("reject" if x==b"reject" else "ok",path)
    print("equal AST, symbols and print bytes",len(a)-a.count(b"reject"),"same rejection",a.count(b"reject"))


if __name__ == "__main__":
    main()
