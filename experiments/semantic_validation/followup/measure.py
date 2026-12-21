from pathlib import Path
from sys import argv
import subprocess

root = Path(__file__).resolve().parent
base = Path(argv[1])
s = (root.parent / "native45.py").read_text()
s = (
    s[: s.index("fn rl45_report")]
    + (root / "alloc.rs").read_text()
    + s[s.index("\nfn main()") :]
)
(base / "measure.py").write_text(
    s.replace("native.tsv", "allocation.tsv").replace("native-logs", "alloc-logs")
)
subprocess.run(["python3", base / "measure.py", base], check=True)
