"""Check the Inspect.thy output. Never count a missing instance as a success."""
from collections import Counter
from pathlib import Path
import sys

root = Path(sys.argv[1])
expected = (root / "all").read_text().splitlines()
modules = Counter()
definitions = Counter()
problems = []
witnesses = Counter()
status_counts = Counter()
for row in (root / "inspect.tsv").read_text().splitlines():
    crate, name, status = row.split("\t")
    stage = crate[-2:]
    if name.startswith("#"):
        modules[crate] += 1
        if status not in {"roundtrip", "cfg(test)"}:
            problems.append(row)
        status_counts[stage, status] += 1
    elif name.startswith("%"):
        if status != "impl":
            problems.append(row)
        status_counts[stage, status] += 1
    elif status in {"definition", "resolution", "trait", "receiver", "method", "body"}:
        problems.append(row)
    else:
        kind = "method" if name.startswith("@") else "function"
        definitions[stage, kind] += 1
        if status == "no witness":
            status_counts[stage, "no witness"] += 1
        else:
            witnesses[stage, kind] += 1

files = Counter({d: len(list((root / d / "src").rglob("*.rs"))) for d in expected})
if not expected or len(expected) != len(files) or modules != files or not definitions:
    raise SystemExit(f"Incomplete coverage {files - modules} {modules - files}")
for row in problems:
    print(row)
print("packages", len(expected))
print("modules and unavailable instances", dict(sorted(status_counts.items())))
print("definitions checked", dict(sorted(definitions.items())))
print("concrete instances checked", dict(sorted(witnesses.items())))
if problems:
    raise SystemExit(f"{len(problems)} failures")
