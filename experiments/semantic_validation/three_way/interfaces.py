"""Replay Stage 1 and Stage 2 public API pairs and Stage 2 borrowed helpers."""

from pathlib import Path
import hashlib
import subprocess
import sys
from replay import writeout

corpus = Path("aliases")
corpus.mkdir()
labels = {}
for d in sorted(Path("allpairs").glob("*_stage[12]")):
    module, stage = d.name.rsplit("_", 1)
    name = module.split("_", 1)[1] + "_s" + stage[-1]
    if name in labels:
        continue
    labels[name] = (module, stage)
    (corpus / name).symlink_to(d.resolve())

for suite, script in [("interface", "cases.py"), ("borrowed", "borrowed.py")]:
    dest = Path(suite)
    dest.mkdir()
    base = dest / "suite"
    subprocess.run(
        [
            sys.executable,
            "RustLightAST/experiments/generated_semantics/" + script,
            corpus,
            base,
        ],
        check=True,
    )
    rows = []
    for d in (base / "manifest").read_text().splitlines():
        module, stage = labels[d]
        lib = (base / d / "lib.rs").read_text()
        for name in (base / d / "names").read_text().splitlines():
            body = lib.split("pub fn " + name + "()", 1)[1].split("\n", 1)[0].strip()
            rows.append(
                (
                    d,
                    name,
                    module,
                    stage,
                    suite,
                    name.removeprefix("check_"),
                    "bool",
                    body,
                )
            )
    (dest / "cases.tsv").write_text(
        "crate\tentry\tmodule\tstage\tgroup\toperation\ttype\tbody\n"
        + "".join("\t".join(r) + "\n" for r in rows)
    )
    (base / "inputs.sha256").write_text(
        "".join(
            f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(base)}\n"
            for f in sorted(base.rglob("*.rs"))
        )
    )
    if suite == "interface":
        ids = {
            p.parent.name: None
            for p in base.glob("*/*_Assertions.rs")
            if p.read_text().startswith("// @isabelle2rust:raw_code_module")
        }
        writeout("interface_cfg", suite, ids, True)
