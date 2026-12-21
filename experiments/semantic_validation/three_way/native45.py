"""Compile once per batch. Isolate native calls in processes, including recursive inputs."""

import concurrent.futures
from pathlib import Path
import resource
import subprocess
import sys

root = Path(sys.argv[1]).resolve()
suite = root / "suite"
logs = root / "native-logs"
logs.mkdir(exist_ok=True)
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def run(d):
    direct = suite / d
    keys = (direct / "names").read_text().splitlines()
    assert len(keys) == len(set(keys)) > 0
    driver = (
        (direct / "lib.rs").read_text()
        + """
fn rl45_report<T:std::fmt::Display>(f:fn()->T) {
    match std::panic::catch_unwind(f) {
        Ok(x)=>println!("{} {}",std::any::type_name::<T>(),x),
        Err(_)=>println!("panic"),
    }
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    match std::env::args().nth(1).unwrap().as_str() {
"""
        + "".join(f'        "{name}"=>rl45_report({name}),\n' for name in keys)
        + """
        _ => unreachable!()
    }
}
"""
    )
    exe = logs / d
    cmd = [
        "rustc",
        "--edition=2024",
        "-A",
        "warnings",
        "--crate-name",
        "check",
        "-C",
        "overflow-checks=yes",
        "-C",
        "panic=unwind",
        "-",
        "-o",
        str(exe),
    ]
    proc = subprocess.run(
        cmd, input=driver, cwd=direct, capture_output=True, text=True, timeout=180
    )
    (logs / (d + ".log")).write_text(proc.stderr)
    rows = []
    for name in keys:
        if proc.returncode:
            result = "rejected"
        else:
            try:
                r = subprocess.run(
                    [exe, name], capture_output=True, text=True, timeout=4
                )
                if r.returncode or len(r.stdout.splitlines()) != 1:
                    (logs / (d + "-" + name + ".log")).write_text(
                        str(r.returncode) + "\n" + r.stderr + r.stdout
                    )
                    result = (
                        "stack_overflow"
                        if "overflowed its stack" in r.stderr
                        else f"host_error_{r.returncode}"
                    )
                else:
                    result = r.stdout.strip()
            except subprocess.TimeoutExpired:
                result = "host_timeout"
        rows.append((d, name, result))
    exe.unlink(missing_ok=True)
    return rows


with (
    concurrent.futures.ThreadPoolExecutor(6) as pool,
    (root / "native.tsv").open("w") as f,
):
    for rows in pool.map(run, (suite / "manifest").read_text().splitlines()):
        for row in rows:
            print(*row, sep="\t", file=f)
        f.flush()
