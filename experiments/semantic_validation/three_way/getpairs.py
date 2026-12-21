from pathlib import Path
import subprocess
import concurrent.futures
import sys
import hashlib

base = Path("wide")
dest = Path("allpairs")
dest.mkdir(exist_ok=False)
logs = dest / "logs"
logs.mkdir()


def run(cmd, file):
    with file.open("wb") as log:
        try:
            return subprocess.run(
                cmd, stdout=log, stderr=subprocess.STDOUT, timeout=140
            ).returncode
        except subprocess.TimeoutExpired:
            return "host_timeout"


def item(lib):
    m = lib.parts
    prefix = f"{m[1]}_{m[3]}_{m[4]}"
    source = lib.parent.parent
    f1 = dest / (prefix + "_stage1")
    f1.symlink_to(source.resolve(), target_is_directory=True)
    f2 = dest / (prefix + "_stage2")
    rc = run(
        [sys.argv[1], str(f1.resolve()), "--out-dir", str(f2.resolve())],
        logs / (prefix + ".log"),
    )
    names = [prefix, str(rc)]
    for d in (f1, f2):
        lib = d / "src/lib.rs"
        if not lib.is_file() or (d == f2 and rc != 0):
            names += ["absent", "-"]
            continue
        code = run(
            [
                "rustc",
                "--edition=2024",
                "--crate-name",
                "check",
                "--crate-type=lib",
                "--emit=metadata",
                "-A",
                "warnings",
                "-C",
                "overflow-checks=yes",
                "-o",
                str(logs / (d.name + ".rmeta")),
                str(lib),
            ],
            logs / (d.name + ".log"),
        )
        h = hashlib.sha256()
        for p in sorted(lib.parent.rglob("*.rs")):
            h.update(p.relative_to(lib.parent).as_posix().encode() + b"\0")
            h.update(hashlib.sha256(p.read_bytes()).digest())
        names += [str(code), h.hexdigest()]
    return "\t".join(names) + "\n"


with (
    (dest / "pairs.tsv").open("w") as stream,
    concurrent.futures.ThreadPoolExecutor(6) as pool,
):
    stream.write("module\toptimizer\tstage1\tstage1_sha256\tstage2\tstage2_sha256\n")
    for row in pool.map(item, sorted(base.glob("*/out/*/export*/src/lib.rs"))):
        stream.write(row)
        stream.flush()
