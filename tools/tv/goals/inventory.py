"""Join the original task rows, the two P3 handoffs, and independent name / type receipts."""

import csv
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path

from signatures import packages, read, require


def lines(p):
    with p.open() as inp:
        for line in inp:
            yield line.rstrip("\n").split("\t")


def write(file, rows):
    with file.open("x") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]), delimiter="\t", lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def sources(named, hol):
    symbols = defaultdict(set)
    owners = defaultdict(set)
    for f in named.glob("*/symbols.tsv"):
        for group, c, path, kind in lines(f):
            if group == "method":
                owners[f.parent.name, c].add(path)
            if group == "constant":
                symbols[f.parent.name, c].add((path, kind))
    src = {}
    for f in named.glob("*/types.tsv"):
        for c, sha, ty in lines(f):
            paths = symbols[f.parent.name, c]
            require(len(paths) <= 1, (f, c, paths))
            path, kind = next(iter(paths), ("", "not_emitted"))
            if kind == "classparam":
                (owner,) = owners[f.parent.name, c]
                path = owner + "." + path.split(".")[-1]
            src[f.parent.name, c, sha] = (path, kind, ty)
    for f in hol.glob("*/hol*.tsv"):
        for path, c, sha, ty in lines(f):
            src[f.stem, c, sha] = (path, "resolved" if path else "not_emitted", ty)
    return src


def inventory(release, named, hol, target, out):
    out.mkdir()
    src = sources(named, hol)
    keys = {(r["record"], r["stage"]): k for r, k, p in packages(release)}
    receipts = {k: s for k, s, n in lines(target / "receipts.tsv")}
    require(set(receipts) == set(keys.values()), "incomplete library scan")
    sig = {}
    for key, path, vis, decl, ids, where, *tys in lines(target / "signatures.tsv"):
        require((key, path) not in sig, (key, path))
        sig[key, path] = (vis, decl, ids, where, tys)
    handoff = {}
    for stage in ["1", "2"]:
        for row in read(release / f"handoff/stage{stage}.tsv"):
            k = stage, row["record"], row["ordinal"]
            require(k not in handoff, k)
            handoff[k] = row
    rows = []
    for t in read(release / "primary/ledger/tasks.tsv"):
        i, stage, c, sha = map(t.get, ["record", "stage", "constant", "type_sha1"])
        old = handoff.pop((stage, i, t["ordinal"]), None)
        key = keys.get((i, stage), "")
        require(bool(key) == (t["status"] == "built"), t)
        if t["adapter"] != "original":
            require(
                old
                and all(t[f] == old[f] for f in ("adapter", "constant", "type_sha1", "generic")),
                t,
            )
            require(
                not key
                or (
                    key == old["key"] and old["library"] == "defined" and receipts[key] == "parsed"
                ),
                t,
            )
        else:
            require(not old, t)
        direct = old["direct_name"] if old else "control"
        if key:
            path, kind, ty = src[i, c, sha]
        else:
            path, kind, ty = "", "export_failed", ""
        path = path.replace(".", "::")
        vis, decl, ids, where, tys = sig.get((key, path), ("", "", "", "", []))
        if kind not in ("fn", "resolved", "classparam"):
            status = kind
        elif receipts[key] != "parsed":
            status = "parse_failed"
        elif not decl:
            status = "missing"
        elif vis.strip() != "pub":
            status = "private"
        elif not tys:
            status = "unresolved_signature"
        else:
            status = "linked"
        rows.append(
            dict(
                **t,
                key=key,
                previous=direct,
                actual=path,
                kind=kind,
                link=status,
                source_type=ty,
                decl=decl,
                formals=ids,
                bounds=where,
                rust_types=json.dumps(tys),
            )
        )
    require(not handoff, "unused P3 entries")
    write(out / "raw.tsv", rows)
    primary = [r for r in rows if r["adapter"] != "original"]
    write(out / "controls.tsv", [r for r in rows if r["adapter"] == "original"])
    groups = defaultdict(list)
    for r in primary:
        groups[r["stage"], r["constant"], r["type_sha1"], r["adapter"]].append(r)

    def ident(r):
        return r["record"] + "#" + r["ordinal"]

    paired = []
    for p in read(release / "handoff/pairs.tsv"):
        for s in ["1", "2"]:
            rs = groups.pop((s, p["constant"], p["type_sha1"], p["adapter"]))
            require(set(r["previous"] for r in rs) == {p["name" + s]}, rs[0]["record"])
            paired.append(
                dict(
                    stage=s,
                    constant=p["constant"],
                    type_sha1=p["type_sha1"],
                    adapter=p["adapter"],
                    links=",".join(sorted(set(r["link"] for r in rs))),
                    sources=",".join(map(ident, rs)),
                )
            )
    require(not groups, "unpaired")
    write(out / "pairs.tsv", paired)
    print("Raw", len(rows), "primary", len(primary), "groups", len(paired))
    print(Counter((r["stage"], r["links"]) for r in paired))
    print(
        Counter(
            (r["previous"], r["link"], r["actual"] != r["module"] + "::" + r["name"])
            for r in primary
            if r["stage"] == "1"
        )
    )
    print("Controls", Counter(r["link"] for r in rows if r["adapter"] == "original"))


if __name__ == "__main__":
    inventory(*(Path(s).resolve() for s in sys.argv[1:]))
