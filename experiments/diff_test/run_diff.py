#!/usr/bin/env python3
"""Compare typed RustLight calls with rustc debug arithmetic on the same source."""

import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
SOURCE = HERE / "cases.rs"
TAGS = ("panic", "bool", "u8", "u16", "u32", "u64", "u128", "usize",
        "i8", "i16", "i32", "i64", "i128", "isize", "timeout", "stuck", "unexpected")


def run(args, **kwargs):
    return subprocess.run(args, check=True, text=True, timeout=900, **kwargs)


def rust_results(work, names):
    shutil.copyfile(SOURCE, work / "cases.rs")
    main = work / "main.rs"
    main.write_text('''include!("cases.rs");
fn report<T: std::fmt::Display>(name: &str, f: fn() -> T) {
    match std::panic::catch_unwind(f) {
        Ok(x) => println!("{} {} {}", name, std::any::type_name::<T>(), x),
        Err(_) => println!("{} panic", name),
    }
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
''' + ''.join(f'    report("{n}", {n});\n' for n in names) + '}\n')
    exe = work / "rust_cases"
    run(["rustc", "+1.94.0", "--edition=2021", "-C", "overflow-checks=yes",
         "-C", "panic=unwind", main, "-o", exe])
    rows = run([exe], stdout=subprocess.PIPE).stdout.splitlines()
    return dict(row.split(" ", 1) for row in rows)


def formal_results(work, names):
    isabelle = os.environ.get("ISABELLE", "isabelle")
    dirs = ["-d", REPO.parent / "Isabelle2Rust", "-d", REPO / "theories"]
    run([isabelle, "build", *dirs, "RustLight_Semantics"])
    run([isabelle, "export", "-n", *dirs, "-O", work, "-x",
         "*RL_Diff_Export:code/**", "RustLight_Semantics"])
    [generated] = work.rglob("rustlight_eval.ML")
    poly_dir = run([isabelle, "getenv", "-b", "ML_HOME"], stdout=subprocess.PIPE).stdout.strip()
    (work / "names").write_text("\n".join(names))
    driver = work / "driver.ML"
    driver.write_text('''fun contents file =
  let val stream = TextIO.openIn file
      val text = TextIO.inputAll stream
  in TextIO.closeIn stream; text end;
fun octets s = map (IntInf.fromInt o Char.ord) (String.explode s);
val names = String.tokens Char.isSpace (contents "names");
val results = RustLight.diff_results (octets (contents "cases.rs")) (map octets names);
val out = TextIO.openOut "formal_results";
val _ = case results of NONE => raise Fail "parse, resolve or elaborate rejected the corpus"
  | SOME rs => ListPair.appEq (fn (name,(tag,x)) =>
      TextIO.output (out, name ^ " " ^ IntInf.toString tag ^ " " ^ IntInf.toString x ^ "\\n")) (names, rs);
val _ = TextIO.closeOut out;
''')
    program = work / "program.ML"
    program.write_bytes(generated.read_bytes() + b"\n" + driver.read_bytes())
    result = subprocess.run([Path(poly_dir) / "poly", "--script", program], cwd=work,
                            capture_output=True, text=True, timeout=900)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    output = (work / "formal_results").read_text()
    results = {}
    for line in output.splitlines():
        name, tag, raw = line.split()
        kind = TAGS[int(tag)]
        value = int(raw.replace("~", "-"))
        results[name] = ("bool " + str(bool(value)).lower() if kind == "bool"
                         else kind if kind in {"panic", "timeout", "stuck", "unexpected"}
                         else f"{kind} {value}")
    return results


def main():
    names = re.findall(r"^pub fn (case_\w+)\(\)", SOURCE.read_text(), re.MULTILINE)
    if len(set(names)) < 30 or len(names) != len(set(names)):
        raise ValueError("Expected at least 30 distinct case functions")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        rust = rust_results(work, names)
        formal = formal_results(work, names)
    if set(rust) != set(names) or set(formal) != set(names):
        raise ValueError("Incomplete test results")
    mismatches = [name for name in names if rust[name] != formal[name]]
    for name in mismatches:
        print(f"{name}: rustc={rust[name]}, eval={formal[name]}")
    panics = sum(value == "panic" for value in rust.values())
    print(f"rustc +1.94.0: {len(names) - panics} returned, {panics} panicked")
    print(f"{len(names) - len(mismatches)}/{len(names)} matched, {len(mismatches)} mismatch")
    raise SystemExit(bool(mismatches))


if __name__ == "__main__":
    main()
