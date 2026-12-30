"""Check evidence for all requests. Do not count goal formation as proof."""

import argparse
import gzip
import hashlib
import tempfile
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from bundle import CLOSED, FAMILIES, FORMED, TAGS, components, encode, records
from inventory import inventory, read, require, write
from plan import setup, tool_lock

JUDGMENTS = dict(R="fn_refinement", T="target_covered", S="source_covered")


def evidence(path, tag, h, row):
    data = gzip.decompress(path.read_bytes())
    require(hashlib.sha1(data).hexdigest() == h, path)

    def has(s):
        return b"\x060=" + s.encode() + b"\x05" in data

    profile = row.get("reason", "ground")
    ground = profile == "ground"
    method = profile == "method"
    require(tag in components(profile), path)
    if tag == "L":
        require(has("Pure.type"), path)
        return hashlib.sha256(data).hexdigest()

    require(has("HOL.Trueprop"), path)
    if tag in "RTSJX":
        require(has("P4_Contract.p4_spec" if ground else "P4_Boundary.p4_extended"), path)
        for label, name in JUDGMENTS.items():
            head = "P4_Boundary.p4_refine" if label == "R" and not ground else "TV_Fn_Spec." + name
            require(has(head) == (label == tag or tag in "JX"), path)
    if tag in "RJX":
        require(has(row["constant"]) and has("P4_Contract.p4_path"), path)
        if not ground:
            require(
                has("P4_Boundary.p4_method_call" if method else "P4_Boundary.p4_entry_call"), path
            )
    if tag in "TS":
        require(has("P4_Contract.p4_calls" if ground else "P4_Boundary.p4_scope"), path)
    else:
        require(has("Bindings.library_" + row["key"].replace("-", "_")), path)
    if profile in FAMILIES:
        ready = "P4_Boundary.p4_ready_method" if method else "RL_Generic.prepare_call"
        admit = "P4_Boundary.p4_admit_method" if method else "P4_Boundary.p4_admit"
        require(has(admit) == (tag in "ADNX"), path)
        require(has("P4_Boundary.p4_rep") == (tag in "MJX"), path)
        if tag in "APDNX":
            require(has(ready) == (tag in "PDX"), path)
        if tag == "D":
            require(has("HOL.All") and has("HOL.implies"), path)
        if tag in "NJX":
            require(has("HOL.Ex"), path)
        if tag == "M":
            require(has("P4_Boundary.p4_method_call") == bool(row["dispatch"]), path)
    return hashlib.sha256(data).hexdigest()


def check_records(base, staging, jobs):
    results = {}
    for rec, heap in jobs:
        d = base / rec
        require(("DONE " + rec + "\n") in (d / "log").read_text(), d)
        for f in (staging / rec).iterdir():
            require(f.read_bytes() == (d / f.name).read_bytes(), d / f.name)
        files = set()
        for stage in "12":
            manifest = []
            for row, tree in records(d, stage):
                j, constant, sha, entry, reason, *hashes = row
                k = rec, stage, j
                require(k not in results, k)
                results[k] = reason, hashes, tree
                if tree:
                    manifest.append(encode(tree))
                    files.update(f"{stage}.{j}.{tag}.yxml.gz" for tag in components(reason))
            require("".join(manifest) == (d / (stage + ".scope.jsonl")).read_text(), d)
        require({p.name for p in d.glob("*.yxml*")} == files, d)
    return results


def summarize(out, rows):
    groups = defaultdict(list)
    for r in rows:
        groups[tuple(r[c] for c in ("stage", "constant", "type_sha1", "adapter"))].append(r)
    grouped = []
    for (stage, c, sha, adapter), rs in sorted(groups.items()):
        statuses = {r["reason"].partition(":")[0] for r in rs}
        reason = next(iter(statuses)) if len(statuses) == 1 else "different_contexts"
        grouped.append(
            dict(
                stage=stage,
                constant=c,
                type_sha1=sha,
                adapter=adapter,
                requested=len(rs),
                packages=len({r["key"] for r in rs if r["key"]}),
                reason=reason,
                sources=",".join(r["record"] + "#" + r["ordinal"] for r in rs),
                R="not_run",
                T="not_run",
                S="not_run",
                proof_attempts=0,
            )
        )
    write(out / "groups.tsv", grouped)
    write(out / "duplicates.tsv", [r for r in grouped if r["requested"] > 1])
    changes = [
        r
        for r in rows
        if r["previous"] != "unique" or r["actual"] != r["module"] + "::" + r["name"]
    ]
    write(out / "mapping-review.tsv", changes)
    write(out / "unsupported.tsv", [r for r in rows if r["reason"] not in FORMED])
    summary = []
    for stage in "12":
        gs = [r for r in grouped if r["stage"] == stage]
        for adapter in sorted(set(r["adapter"] for r in gs)) + ["all"]:
            group = [r for r in gs if adapter in (r["adapter"], "all")]
            counts = Counter(r["reason"] for r in group)
            total = len(group)
            compiled = total - counts["export_failed"]
            summary.append(
                dict(
                    stage=stage,
                    adapter=adapter,
                    requested=total,
                    compiled=compiled,
                    closed=sum(counts[p] for p in CLOSED),
                    families=sum(counts[p] for p in FAMILIES),
                    formed=sum(counts[p] for p in FORMED),
                    unformed=compiled - sum(counts[p] for p in FORMED),
                    proved=0,
                )
            )
            print(summary[-1], flush=True)
        print("Reasons", stage, Counter(r["reason"] for r in gs))
        print("Separate package contexts", stage, sum(r["packages"] > 1 for r in gs))
    write(out / "summary.tsv", summary)
    counts = Counter((r["stage"], r["reason"]) for r in grouped)
    write(
        out / "reasons.tsv",
        [dict(stage=s, reason=k, count=n) for (s, k), n in sorted(counts.items())],
    )
    print("Sources", len({(r["constant"], r["type_sha1"]) for r in grouped}))
    print("Certified terms", sum(len(components(r["reason"])) for r in rows))
    print("Source holds", sum(r["dependency_review"].startswith("hold") for r in rows))


def verify_terms(args):
    base, row, hashes = args
    actual = dict(zip(components(row["reason"]), hashes))
    for tag in TAGS:
        h = actual.get(tag)
        p = Path(row["record"]) / f"{row['stage']}.{row['ordinal']}.{tag}.yxml.gz"
        row[tag + "_file"] = str(p) if h else ""
        row[tag + "_sha256"] = evidence(base / p, tag, h, row) if h else ""
    return row


def main(a):
    out = a.output.resolve()
    require((a.goals / "contract.lock").read_text() == tool_lock(), "changed goal generator")
    out.mkdir()
    with tempfile.TemporaryDirectory(dir=out) as temp:
        tmp = Path(temp)
        inventory(a.release, a.named, a.hol, a.targets, tmp / "links")
        jobs = setup(a.release, tmp / "links", a.targets, a.named, a.hol, tmp, [])
        results = check_records(a.goals, tmp, jobs)
        raw = read(tmp / "links/raw.tsv")
    holds = {r["constant"]: r["reason"] for r in read(a.holds)} if a.holds else {}
    contract = hashlib.sha256(tool_lock().encode()).hexdigest()
    pending = []
    for r in raw:
        if r["adapter"] == "original":
            continue
        rec, stage, j = r["record"], r["stage"], r["ordinal"]
        key = rec, stage, j
        if r["link"] == "linked":
            reason, hashes, tree = results.pop(key)
        else:
            reason, hashes, tree = r["link"], [], None
        require(reason not in CLOSED or r["generic"] == "False", key)
        require(reason not in FAMILIES or r["generic"] == "True", key)
        row = dict(
            **r,
            reason=reason,
            scope_file=str(Path(rec) / (stage + ".scope.jsonl")) if tree else "",
            scope_sha256=hashlib.sha256(encode(tree).encode()).hexdigest() if tree else "",
            dispatch=",".join(tree.get("dispatch", [])) if tree else "",
            contract_sha256=contract,
            dependency_review=(
                "hold: " + holds[r["constant"]] if r["constant"] in holds else "pending"
            ),
            R="not_run",
            T="not_run",
            S="not_run",
            proof_attempts=0,
        )
        pending.append((a.goals, row, hashes))
    with ProcessPoolExecutor(max_workers=a.jobs) as pool:
        rows = list(pool.map(verify_terms, pending, chunksize=16))
    require(not results, "unmatched results")
    require(set(holds) <= {r["constant"] for r in rows}, "orphan source warning")
    write(out / "requests.tsv", rows)
    summarize(out, rows)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("release", "targets", "named", "hol", "goals", "output"):
        ap.add_argument(arg, type=Path)
    ap.add_argument("--holds", type=Path)
    ap.add_argument("--jobs", type=int, default=4)
    main(ap.parse_args())
