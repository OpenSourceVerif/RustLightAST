"""Audit two independent executions. Only Isabelle can issue a proof receipt."""
import argparse
import csv
import hashlib
from collections import Counter, defaultdict
from pathlib import Path

from run import check_package, inventory, read, require
from catalog import table
from bundle import components


def lines(folder, name):
    path = folder / (name + ".tsv")
    if path.exists():
        with path.open() as stream:
            yield from csv.reader(stream, delimiter="\t")


def file_hash(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def token(path, h):
    require(hashlib.sha1(path.read_bytes()).hexdigest() == h, path)


def classify(profile, hold, statuses, joint):
    if profile == "export_failed":
        require(not statuses and not joint, profile)
        return "export_failed"
    require(set(statuses) == set(components(profile)), profile)
    closed = all(statuses[t] == "proved" for t in "RTS")
    require(joint == (closed and len(statuses) == 3) and not (hold and joint), profile)
    if hold:
        return "source_hold"
    if "invalid" in statuses.values():
        return "sort_boundary"
    if profile in {"method", "generic"}:
        return "open_family"
    if joint:
        return "joint"
    if statuses["S"] == "refuted":
        return "source_refuted"
    return "open"


def prior(order, caller, callee):
    require(callee in order and caller in order and caller[0] == callee[0]
            and order[callee] < order[caller], (caller, callee))


def pair(a, record, tasks, manifest, details, uses):
    d, other = a.first / record, a.second / record
    check_package(a.p4 / "verified" / record)
    files = {p.name for p in d.iterdir()} - {"log"}
    require(files == {p.name for p in other.iterdir()} - {"log"}, record)
    for name in sorted(files):
        h = file_hash(d / name)
        require(h == file_hash(other / name), (record, name))
        manifest.write(f"{h}  {record}/{name}\n")
    seen = set()
    for k, i, c, sha, target, profile, key in lines(d, "bindings"):
        task = tasks[k, i]
        require((k, i) not in seen and [c, sha, target, profile, key] ==
                [task[x] for x in ("constant", "type_sha1", "actual", "reason", "key")], record)
        seen.add((k, i))
    require(seen == set(tasks), record)
    holds = {t for t, r in tasks.items() if r["dependency_review"].startswith("hold:")}
    require(holds == {tuple(x) for x in lines(d, "holds")}, record)
    order, summaries, steps = {}, {}, Counter()
    audit = set()
    for k, i, h, n in lines(d, "contracts"):
        require((k, i) not in order and (k, i) not in holds and int(n) >= 0, record)
        require(tasks[k, i]["reason"] == "ground", record)
        order[k, i] = len(order)
        summaries[k, i] = h
        token(d / f"{k}.{i}.contract", h)
        audit.add(f"AUDIT {k}.{i}.contract")
    for k, i, j, action, h in lines(d, "steps"):
        require((k, i) in order and steps[k, i] == int(j), record)
        if j == "0":
            require(action in {"align", "synthesize"}, record)
        steps[k, i] += 1
        token(d / f"{k}.{i}.{j}.step", h)
        if action.startswith("callee/"):
            callee = action.split("/")[1]
            prior(order, (k, i), (k, callee))
            u, v = tasks[k, i], tasks[k, callee]
            require(u["key"] == v["key"] and u["actual"] != v["actual"], record)
            uses.append(dict(record=record, stage=k, caller=i, callee=callee, step=j,
                             source=u["constant"], target=u["actual"], called=v["constant"],
                             path=v["actual"], contract=summaries[k, callee], environment=u["key"]))
    require(set(steps) == set(order), record)
    barriers = {(k, i): why for k, i, why in lines(d, "barriers")}
    joint = set()
    for k, i, h in lines(d, "joint"):
        require((k, i) not in joint and (k, i) in order, record)
        token(d / f"{k}.{i}.joint", h)
        joint.add((k, i))
    output = defaultdict(dict)
    for k, i, profile, tag, h, state, action, n, proof in lines(d, "checked"):
        t = tasks[k, i]
        base = f"{k}.{i}.{tag}"
        require(profile == t["reason"] and tag not in output[k, i], base)
        raw = d / (base + ".yxml")
        token(raw, h)
        require(file_hash(raw) == t[tag + "_sha256"], raw)
        require(state in {"proved", "refuted", "partial", "pending", "invalid"}, base)
        require((int(n) == 0) == (state in {"proved", "refuted"}), base)
        require(tag in "RTS" or state in {"pending", "invalid"}, base)
        if state == "refuted":
            require(tag == "S" and action == "unbounded_input", base)
        if tag == "R" and state == "proved":
            require((k, i) in order and action == "forward", base)
            audit.add("AUDIT " + base)
        if state in {"invalid", "pending"}:
            require(proof == "-" and int(n) == 1, base)
            residual = raw.name
        else:
            token(d / (base + ".state"), proof)
            residual = base + ".state" if int(n) else ""
        if residual:
            details.writerow([record, k, i, tag, state, action, n, residual, h, proof])
        output[k, i][tag] = (state, action)
    require(set(output) == set(tasks), record)
    for folder in (d, other):
        actual = {s for s in (folder / "log").read_text().splitlines() if s.startswith("AUDIT ")}
        require(actual == audit, record)
    return {(record, k, i): (res, (k, i) in joint, barriers.get((k, i), "-"))
            for (k, i), res in output.items()}


def main(a):
    a.out.mkdir()
    tasks = inventory(a.p4)
    for root in (a.first, a.second):
        require(set(tasks) == {p.name for p in root.iterdir() if p.is_dir()}, root)
    require(file_hash(a.first / "summary.tsv") == file_hash(a.second / "summary.tsv"), "summary")
    data, uses = {}, []
    with (a.out / "manifest.sha256").open("x") as manifest, (a.out / "remaining.tsv").open("x") as f:
        details = csv.writer(f, delimiter="\t", lineterminator="\n")
        details.writerow("record stage ordinal tag state step premises file input_sha1 state_sha1".split())
        for name, rows in sorted(tasks.items()):
            data.update(pair(a, name, rows, manifest, details, uses))
    if uses:
        table(a.out / "calls.tsv", uses)
    groups, requests, results = defaultdict(list), [], []
    keys = ("stage", "constant", "type_sha1", "adapter")
    for t in read(a.p4 / "audit/requests.tsv"):
        identity = (t["record"], t["stage"], t["ordinal"])
        terms, joint, barrier = data.pop(identity, ({}, False, "-"))
        state = classify(t["reason"], t["dependency_review"].startswith("hold:"),
                         {tag: x[0] for tag, x in terms.items()}, joint)
        row = {k: t[k] for k in (*keys, "record", "ordinal", "dataset", "actual", "reason")}
        row.update(state=state, barrier=barrier)
        for tag in "RTS":
            row[tag], row[tag + "_step"] = terms.get(tag, ("-", "-"))
        groups[tuple(t[k] for k in keys)].append(row)
        requests.append(row)
    require(not data, "unexpected tasks")
    table(a.out / "requests.tsv", requests)
    for group in read(a.p4 / "audit/groups.tsv"):
        g = {k: group[k] for k in (*keys, "reason", "sources")}
        rows = groups.pop(tuple(g[k] for k in keys))
        require(len(rows) == int(group["requested"]) and {r["reason"] for r in rows} == {g["reason"]}, g)
        require(sorted(r["record"] + "#" + r["ordinal"] for r in rows) == sorted(g["sources"].split(",")), g)
        for field in ("state", "R", "T", "S"):
            values = {r[field] for r in rows}
            g[field] = values.pop() if len(values) == 1 else "mixed"
        results.append(g)
    require(not groups, "unknown groups")
    table(a.out / "groups.tsv", results)
    for state in ("joint", "source_refuted", "source_hold", "sort_boundary"):
        subset = [r for r in results if r["state"] == state]
        if subset:
            table(a.out / (state + ".tsv"), subset)
    summary = []
    for k in sorted({g["stage"] for g in results}):
        for adapter in ["all"] + sorted({g["adapter"] for g in results}):
            batch = [g for g in results if g["stage"] == k and adapter in ("all", g["adapter"])]
            counts = Counter(r["state"] for r in batch)
            entry = dict(stage=k, adapter=adapter, requested=len(batch),
                         compiled=len(batch) - counts["export_failed"])
            entry.update({s: counts[s] for s in ("export_failed", "source_hold", "sort_boundary",
                          "open_family", "open", "mixed", "source_refuted", "joint")})
            for tag in "RTS":
                entry[tag + "_leaf"] = sum(r[tag] == "proved" for r in batch)
            entry["RT"] = sum(r["R"] == r["T"] == "proved" and r["state"] in
                              {"joint", "source_refuted", "open"} for r in batch)
            summary.append(entry)
    table(a.out / "summary.tsv", summary)
    print("Matched", len(tasks), "pairs,", len(requests), "requests,", len(results), "groups,", len(uses), "calls")
    print((a.out / "summary.tsv").read_text(), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("p4", "first", "second", "out"):
        parser.add_argument(name, type=Path)
    main(parser.parse_args())
