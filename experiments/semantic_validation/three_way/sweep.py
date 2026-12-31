from pathlib import Path
import re
import hashlib

test = Path("Isabelle2Rust/test")
root = Path("wide")
root.mkdir(exist_ok=True)
lines = []
for category in ["unit", "regression", "example", "fpp"]:
    output = root / category
    output.mkdir(exist_ok=True)
    session = "TV45_" + category
    decls = []
    for src in sorted((test / category).rglob("*.thy")):
        s = src.read_text()
        if "Rust_Base_Setup" not in s:
            continue
        if category != "fpp" and not re.search(r"\bin Rust\b", s):
            continue
        # Qualify the session name in stand-alone imports for this aggregate build.
        tmp = re.sub(r"(?<![\w.])Rust_Base_Setup\b", "Rust.Rust_Base_Setup", s)
        tmp = re.sub(
            r"(?:\.\./)+translate/code",
            str(Path("Isabelle2Rust").absolute() / "translate/code"),
            tmp,
        )
        assert not (output / src.name).exists(), src
        (output / src.name).write_text(tmp)
        if re.search(r"\bin Rust\b", s):
            decls.append(src.stem)
            lines.append(
                [
                    category,
                    src.stem,
                    str(src),
                    hashlib.sha256(src.read_bytes()).hexdigest(),
                ]
            )
    print(category, len(decls))
    header = f'session {session} = Rust +\n  options [document = false, quick_and_dirty = false, timeout = 1200]\n  sessions "HOL-Library"\n  theories\n'
    (output / "ROOT").write_text(
        header
        + "".join(f'    "{d}"\n' for d in decls)
        + "".join(
            f'  export_files (in "out/{d}") [2] "{session}.{d}:code/**"\n'
            for d in decls
        )
    )
(root / "theories.tsv").write_text("".join("\t".join(r) + "\n" for r in lines))
