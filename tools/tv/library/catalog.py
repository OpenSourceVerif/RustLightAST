"""Map the audited Isabelle facts to source, separately indexing declarations."""

import argparse
import csv
import hashlib
import re
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DECLARATION = re.compile(
    r"^\s*(?:private\s+|qualified\s+)?(lemma|theorem|lemmas|corollary|inductive)"
    r"\s+(?:\(in [^)]+\)\s+)?([\w'.]+)"
)


def table(path, rows):
    with path.open("x", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def catalogue(report, out):
    out.mkdir()
    with report.open() as stream:
        facts = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    sources = {}
    decls = []
    files = []
    for folder in ("theories/semantics", "theories/tv"):
        for f in sorted((ROOT / folder).rglob("*.thy")):
            path = f.relative_to(ROOT)
            source = str(path)
            sha = hashlib.sha256(f.read_bytes()).hexdigest()
            origin = "library" if path.parent == Path("theories/tv/library") else "previous"
            files.append(dict(source=source, sha256=sha, origin=origin))
            for number, line in enumerate(f.read_text().splitlines(), 1):
                match = DECLARATION.match(line)
                if match:
                    kind, name = match.groups()
                    row = dict(source=source, line=number, kind=kind, name=name, origin=origin)
                    decls.append(row)
                    sources.setdefault((f.stem, name), []).append(row)
    counts = Counter()
    for fact in facts:
        if not fact["dependencies"] or not fact["proposition"] or not fact["term_sha1"]:
            raise ValueError(fact["fact"])
        parts = re.sub(r"\(\d+\)$", "", fact["fact"]).split(".")
        name = parts[-2] if parts[-1] == "intros" else parts[-1]
        (location,) = sources[parts[0], name]
        fact.update(location)
        counts[fact["collection"], fact["origin"]] += 1
    table(out / "sources.tsv", files)
    table(out / "declarations.tsv", decls)
    table(out / "facts.tsv", facts)
    table(out / "groups.tsv", [
        dict(collection=c, origin=o, facts=n) for (c, o), n in sorted(counts.items())
    ])
    print("Sources", len(files), "named declarations", len(decls))
    print("Registered facts", len(facts), "distinct terms", len({f["term_sha1"] for f in facts}))
    print("Origins", dict(Counter(f["origin"] for f in facts)))
    print("Groups", len({f["collection"] for f in facts}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    catalogue(args.report, args.out)
