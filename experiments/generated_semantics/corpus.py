"""Rebuild the two-stage corpus in a fresh working directory."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import sys

translator, optimizer = [Path(s).resolve(strict=True) for s in sys.argv[1:]]
tests = translator / "test"
crates = Path("crates")
crates.mkdir()
sources = []
for path in sorted(tests.rglob("*.thy")):
    text = path.read_text()
    if re.search(r'imports\s+(?:[^\n]*?\s+)?[\w."-]*Rust_Base_Setup', text) or '"Rust.Rust_Base_Setup"' in text:
        sources.append(path)
if not sources:
    raise SystemExit("No Rust_Base_Setup tests")
counts = Counter(p.stem for p in sources)
with Path("sources").open("w") as log:
    for p in sources:
        print(sha256(p.read_bytes()).hexdigest(), p, file=log)


def export(folder, session, paths, prefix):
    if not paths:
        return
    folder.mkdir()
    names = [p.stem for p in paths]
    assert len(set(names)) == len(names)
    for p in paths:
        # Move the theories to a child of Rust. Qualify the parent import only.
        text = re.sub(r'(imports\s+)Rust_Base_Setup\b', r'\1"Rust.Rust_Base_Setup"', p.read_text())
        (folder / p.name).write_text(text)
    with (folder / "ROOT").open("w") as root:
        print("session", session, "= Rust +", file=root)
        print('  options [document = false, quick_and_dirty = false]', file=root)
        print('  sessions "HOL-Library"\n  theories', *names, file=root)
        for n in names:
            print(f'  export_files (in "exports/{prefix}{n}") [2] "{session}.{n}:code/**"', file=root)
    subprocess.run(["isabelle", "build", "-e", "-j1", "-o", "threads=6",
                    "-d", translator, "-D", folder], check=True)
    for manifest in sorted((folder / "exports").rglob("Cargo.toml")):
        src = manifest.parent
        name = src.parent.name + "_" + src.name
        one, two = (crates / (name + suffix) for suffix in ("_s1", "_s2"))
        shutil.copytree(src, one)
        subprocess.run([optimizer, one, "--out-dir", two], check=True, timeout=180)
        for pkg in (one, two):
            subprocess.run(["rustc", "--edition=2024", "-Awarnings", "--crate-type=lib",
                            "--emit=metadata", pkg / "src/lib.rs", "-o", "check.rmeta"], check=True)


duplicates = [p for p in sources if counts[p.stem] > 1 and "example" in p.parts]
export(Path("inputs"), "LayerOne_Export", [p for p in sources if p not in duplicates], "")
export(Path("examples"), "LayerOneExamples", duplicates, "Example_")
packages = sorted(crates.iterdir())
if not packages or any(not (d / "src/lib.rs").is_file() for d in packages):
    raise SystemExit("Missing exports")
Path("all").write_text("".join(f"{d}\n" for d in packages))
with Path("input.sha256").open("w") as log:
    for src in sorted(crates.glob("*/src/**/*.rs")):
        print(sha256(src.read_bytes()).hexdigest(), src, file=log)
print(len(sources), "theories,", len(packages), "packages including both stages")
