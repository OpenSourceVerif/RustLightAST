import subprocess
import sys
from pathlib import Path

out = Path(sys.argv[1]).resolve()
with (out.parent / "native.tsv").open("w") as log:
    for d in (out / "manifest").read_text().splitlines():
        path = out / d
        names = (path / "names").read_text().splitlines()
        main = (
            (path / "lib.rs").read_text()
            + """
fn report<T: std::fmt::Display>(n:&str,f:fn()->T) {
    match std::panic::catch_unwind(f) {
        Ok(x) => println!("{}\\t{} {}",n,std::any::type_name::<T>(),x),
        Err(_) => println!("{}\\tpanic",n),
    }
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
"""
            + "".join(f'    report("{n}",{n});\n' for n in names)
            + "}\n"
        )
        driver = out / "driver"
        driver.mkdir(exist_ok=True)
        exe = driver / "native"
        cmd = [
            "rustc",
            "--edition=2024",
            "--crate-name",
            "check",
            "-A",
            "warnings",
            "-C",
            "overflow-checks=yes",
            "-C",
            "panic=unwind",
            "-",
            "-o",
            str(exe),
        ]
        proc = subprocess.run(
            cmd, cwd=path, input=main, capture_output=True, text=True, timeout=180
        )
        (path / "compile.log").write_text(proc.stderr)
        if proc.returncode:
            print(d, proc.stderr[:250])
            rows = [n + "\trejected" for n in names]
        else:
            rows = subprocess.run(
                [exe], check=True, capture_output=True, text=True, timeout=30
            ).stdout.splitlines()
        assert [r.split("\t")[0] for r in rows] == names
        for row in rows:
            print(d, row, sep="\t", file=log, flush=True)
