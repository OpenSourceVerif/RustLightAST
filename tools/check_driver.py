"""Run the existing split frontend driver's tests against a grouped package."""
from pathlib import Path
import argparse
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DRIVER = ROOT / "experiments/frontend_driver"


def build(package, project):
    for folder in ("src", "tests"):
        shutil.copytree(DRIVER / folder, project / folder)
    shutil.copy(DRIVER / "Cargo.lock", project)
    manifest = (DRIVER / "Cargo.toml").read_text()
    (project / "Cargo.toml").write_text(manifest.replace(
        "../../theories/frontend/generated/split/export1", package.resolve().as_posix()))
    # Adapt imports only. Keep all assertions from the split driver.
    for path in project.rglob("*.rs"):
        code = path.read_text()
        for source, target in [("RL_Ident::{Symtab, initial_symtab}", "ast::Symtab, util::initial_symtab"),
                               ("RL_Ident::{Ident, sym_clone}", "ast::Ident, util::sym_clone"),
                               ("RL_Ident::", "ast::"), ("RL_Ops::", "ast::"), ("RL_Syntax::", "ast::"),
                               ("RustLight_Export_Setup::", "util::"), ("Lexer::", "parser::"),
                               ("Parse_Types::", "parser::"), ("Parse_Expr::", "parser::"),
                               ("Parser::", "parser::"), ("Printer::", "printer::")]:
            code = code.replace(source, target)
        path.write_text(code)
    subprocess.run(["cargo", "+1.94.0", "test", "--locked", "--manifest-path", project / "Cargo.toml"],check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path, nargs="?", default=ROOT)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        build(args.package, Path(temp))
