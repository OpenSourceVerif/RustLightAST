"""Prepare private source heaps and a disposable Rust serializer observer."""

import argparse
import os
import shutil
import subprocess
from pathlib import Path

from signatures import AST, HERE, require


def prepare(release, seed, base, threads):
    gen = AST.parent / "Isabelle2Rust"
    base.mkdir()
    observer = base / "observe"
    source = base / "source"
    (observer / "prep").mkdir(parents=True)
    (observer / "hol").mkdir()
    (source / "named").mkdir(parents=True)
    shutil.copytree(seed, observer / "home")
    shutil.copytree(seed, source / "home")
    shutil.copyfile(release / "named/prep/ROOT", observer / "prep/ROOT")
    shutil.copytree(gen / "translate", observer / "translate")
    root, sep, _ = (gen / "ROOT").read_text().partition('session "Rust-HOL')
    require(sep, "expected separate Rust session")
    (observer / "ROOT").write_text(root)
    serializer = observer / "translate/code_rust.ML"
    lines = serializer.read_text().splitlines(keepends=True)
    (at,) = [i for i, s in enumerate(lines) if s.startswith("    val logical = Tab.make ")]
    lines.insert(at + 1, (HERE / "trace.ML").read_text())
    serializer.write_text("".join(lines))
    hol = """session P1Hol in "candidates" = RustLight_TV_Numeric +
  options [timeout=1800,quick_and_dirty=false]
  sessions "HOL-Library" "HOL-Number_Theory" "HOL-Data_Structures" "HOL-Examples" "HOL-Computational_Algebra"
  theories [document=false] Candidates P1Base P1Big P1Checked P1Binary

"""
    named = """session P4Named in "named" = RustLight_TV_Numeric +
  options [timeout=900,quick_and_dirty=false]
  sessions "HOL-Library"
  theories "HOL-Library.Multiset"
"""
    for root in (source, observer / "hol"):
        shutil.copytree(release / "hol/candidates", root / "candidates")
    (source / "ROOT").write_text(hol + named)
    (observer / "hol/ROOT").write_text(hol.replace("RustLight_TV_Numeric", "Rust"))

    def build(d, args):
        with (d / "build.log").open("w") as log:
            subprocess.run(
                ["isabelle", "build", "-b", "-v", "-o", f"threads={threads}", *args],
                env=dict(os.environ, USER_HOME=str(d / "home")),
                check=True,
                stdout=log,
                stderr=subprocess.STDOUT,
            )

    build(
        observer,
        ["-d", observer, "-d", observer / "prep", "-d", observer / "hol", "TVP1_Named", "P1Hol"],
    )
    build(source, ["-d", gen, "-d", AST / "theories", "-D", source])


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("release", "seed", "output"):
        ap.add_argument(arg, type=Path)
    ap.add_argument("--threads", type=int, default=8)
    a = ap.parse_args()
    prepare(a.release.resolve(), a.seed.resolve(), a.output.resolve(), a.threads)
