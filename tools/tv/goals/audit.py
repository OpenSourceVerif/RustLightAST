"""Check evidence for all requests. Do not count goal formation as proof."""

import argparse
import gzip
import hashlib
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

from inventory import inventory, lines, read, require, write
from plan import setup, tool_lock
from signatures import HERE

JUDGMENTS = dict(R="fn_refinement", T="target_covered", S="source_covered")


def evidence(path, tag, h, row):
    data = gzip.decompress(path.read_bytes())
    require(hashlib.sha1(data).hexdigest() == h, path)

    def has(s):
        return b"\x060=" + s.encode() + b"\x05" in data

    require(has("HOL.Trueprop") and has("P4_Contract.p4_spec"), path)
    for label, name in JUDGMENTS.items():
        require(has("TV_Fn_Spec." + name) == (label == tag), path)
    if tag == "R":
        require(
            has(row["constant"])
            and has("P4_Contract.p4_path")
            and has("Bindings.library_" + row["key"].replace("-", "_")),
            path,
        )
    else:
        require(has("P4_Contract.p4_calls"), path)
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
            tasks = [r[:4] for r in lines(d / (stage + ".entries"))]
            out = list(lines(d / (stage + ".results")))
            require(tasks == [r[:4] for r in out], d)
            for j, constant, sha, entry, reason, *hashes in out:
                k = rec, stage, j
                require(k not in results and len(hashes) == 3 and reason, k)
                results[k] = reason, hashes
                if reason == "generated":
                    files.update(f"{stage}.{j}.{tag}.yxml.gz" for tag in JUDGMENTS)
                else:
                    require(hashes == ["", "", ""], k)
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
    write(out / "unsupported.tsv", [r for r in rows if r["reason"] != "generated"])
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
                    formed=counts["generated"],
                    unformed=compiled - counts["generated"],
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
    print("Certified terms", 3 * sum(r["reason"] == "generated" for r in rows))
    print("Source holds", sum(r["dependency_review"].startswith("hold") for r in rows))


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
    contract = hashlib.sha256((HERE / "P4_Contract.thy").read_bytes()).hexdigest()
    rows = []
    for r in raw:
        if r["adapter"] == "original":
            continue
        rec, stage, j = r["record"], r["stage"], r["ordinal"]
        key = rec, stage, j
        if r["link"] == "linked":
            reason, hashes = results.pop(key)
        else:
            reason, hashes = r["link"], ["", "", ""]
        require(reason != "generated" or r["generic"] == "False", key)
        row = dict(
            **r,
            reason=reason,
            contract_sha256=contract,
            dependency_review=(
                "hold: " + holds[r["constant"]] if r["constant"] in holds else "pending"
            ),
            R="not_run",
            T="not_run",
            S="not_run",
            proof_attempts=0,
        )
        for tag, h in zip(JUDGMENTS, hashes):
            p = Path(rec) / f"{stage}.{j}.{tag}.yxml.gz"
            row[tag + "_file"] = str(p) if h else ""
            row[tag + "_sha256"] = evidence(a.goals / p, tag, h, r) if h else ""
        rows.append(row)
    require(not results, "unmatched results")
    require(set(holds) <= {r["constant"] for r in rows}, "orphan source warning")
    write(out / "requests.tsv", rows)
    summarize(out, rows)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("release", "targets", "named", "hol", "goals", "output"):
        ap.add_argument(arg, type=Path)
    ap.add_argument("--holds", type=Path)
    main(ap.parse_args())
