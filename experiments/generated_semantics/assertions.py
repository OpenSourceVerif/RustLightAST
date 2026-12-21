"""Run the native tests from modules disabled in the library configuration."""
from pathlib import Path
import subprocess

out = Path("native-tests")
out.mkdir()
packages = set()
for line in Path("inspect.tsv").read_text().splitlines():
    package, module, status = line.split("\t")
    if status == "cfg(test)":
        packages.add(Path(package))
for package in sorted(packages):
    exe = out / package.name
    subprocess.run(["rustc", "--edition=2024", "-Awarnings", "--test",
                    package / "src/lib.rs", "-o", exe], check=True, timeout=180)
    subprocess.run([exe], check=True, timeout=60)
print("Tested packages", len(packages))
