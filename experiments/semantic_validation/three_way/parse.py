from pathlib import Path
import shutil

out = Path("parse")
suite = out / "suite"
suite.mkdir(parents=True)
names = []
for d in sorted(Path("allpairs").glob("*_stage[12]")):
    if not (d / "src/lib.rs").exists():
        continue
    names.append(d.name)
    target = suite / d.name
    shutil.copytree(d / "src", target)
    # An absent name is distinguished by observe_call after parsing. Never
    # include these sentinel rows in any count of executed programs.
    (target / "names").write_text("case_sentinel_not_defined_45\n")
(suite / "manifest").write_text("\n".join(names) + "\n")
(out / "originals").symlink_to(Path("allpairs").resolve())
src = Path("RustLightAST/experiments/semantic_validation/Screen.thy").read_text()
(out / "Screen.thy").write_text(src)
