"""Reproduce the unoptimized RustLight frontend from the Isabelle theories."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

EXPORT = Path(__file__).resolve().parent
ROOT = EXPORT.parents[1]
SEED = ROOT / "unoptimized"
SPLIT = ROOT / "theories/frontend/generated/split/export1"


def hashes(root):
    paths = [root / "Cargo.toml", root / "Cargo.lock", root / "ORIGIN.tsv", *sorted((root / "src").rglob("*.rs"))]
    return "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(root)}\n"
                   for p in paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, default=ROOT.parent / "Isabelle2Rust")
    parser.add_argument("--reuse-split", action="store_true", help="skip Isabelle for layout development")
    parser.add_argument("--output", type=Path, help="write a new directory instead of checking unoptimized/src")
    args = parser.parse_args()
    if not args.reuse_split:
        subprocess.run([os.getenv("ISABELLE", "isabelle"), "build", "-b", "-e",
                        "-d", args.backend, "-d", ROOT / "theories", "RustLight_Frontend_Split"], check=True)
    cargo = ["cargo", "+1.94.0"]
    with tempfile.TemporaryDirectory() as temp:
        out = (args.output or Path(temp) / "frontend").resolve()
        subprocess.run([*cargo, "run", "--locked", "--manifest-path",
                        EXPORT / "frontend-layout/Cargo.toml", "--", SPLIT, out], check=True)
        (out / "Cargo.lock").write_bytes((SEED / "Cargo.lock").read_bytes())
        (out / "SHA256SUMS").write_text(hashes(out))
        if not args.output:
            if hashes(out) != hashes(SEED) or hashes(out) != (SEED / "SHA256SUMS").read_text():
                raise SystemExit("Unoptimized frontend differs. Inspect a fresh --output before publishing.")
        subprocess.run([*cargo, "check", "--locked",
                        "--manifest-path", out / "Cargo.toml"], check=True)


if __name__ == "__main__":
    main()
