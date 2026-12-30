"""Join a complete replay with the P4 denominator and checked rule inventory."""

import argparse
import csv
from collections import Counter, defaultdict
from pathlib import Path

from catalog import table
from replay import components, read, records, require


def status(rows):
    if not rows:
        raise ValueError("Missing obligations")
    return "sort_boundary" if any(r[0] == "sort_boundary" for r in rows.values()) else "open"


def check(label, rule, detail, names):
    if rule == "sort_boundary":
        require(detail not in ("", "-"), label)
    elif label in "RTS":
        require(rule in names[label] and int(detail) > 0, (label, rule, detail))
    else:
        require(rule == detail == "-", (label, rule))


def load(replay, p4, names):
    results = {}
    for folder in sorted(p for p in replay.iterdir() if p.is_dir()):
        expected = {}
        for stage in "12":
            for row, tree in records(p4 / "verified" / folder.name, stage):
                require(tree is not None, row)
                for label, h in tree["terms"].items():
                    expected[stage, row[0], label] = (row[4], h)
        with (folder / "checked.tsv").open() as stream:
            for stage, ordinal, profile, label, h, rule, detail in csv.reader(stream, delimiter="\t"):
                require(expected.pop((stage, ordinal, label)) == (profile, h), folder)
                check(label, rule, detail, names)
                result = results.setdefault((folder.name, stage, ordinal), {})
                result[label] = (rule, detail)
        require(not expected, folder)
    return results


def main(a):
    a.out.mkdir()
    facts = read(a.catalog / "facts.tsv")
    names = {}
    for tag, code in zip("RTS", ("refinement", "target", "source")):
        names[tag] = {f["fact"] for f in facts if f["collection"] == f"tv_{code}_rules"}
        require(names[tag], tag)
    evidence = load(a.replay, a.p4, names)
    groups = defaultdict(list)
    inputs = []
    count = Counter()
    for task in read(a.p4 / "audit/requests.tsv"):
        row = {k: task[k] for k in ("record", "stage", "ordinal", "constant", "type_sha1",
                                   "adapter", "reason", "dependency_review")}
        key = (row["record"], row["stage"], row["ordinal"])
        terms = evidence.pop(key, {})
        require(set(terms) == set(components(row["reason"])), key)
        if row["reason"] == "export_failed":
            require(not terms, key)
            row["state"] = "export_failed"
        else:
            row["state"] = status(terms)
        for tag in "RTS":
            row[tag + "_rule"] = terms.get(tag, ("-", "-"))[0]
        row["invalid_constants"] = "|".join(
            f"{tag}={why}" for tag, (rule, why) in terms.items() if rule == "sort_boundary"
        )
        count.update(rule for rule, _ in terms.values())
        groups[tuple(row[k] for k in ("stage", "constant", "type_sha1", "adapter"))].append(row)
        inputs.append(row)
    require(not evidence, "Unmatched receipt")
    summary = []
    for row in read(a.p4 / "audit/groups.tsv"):
        key = tuple(row[k] for k in ("stage", "constant", "type_sha1", "adapter"))
        rows = groups.pop(key)
        require(len(rows) == int(row["requested"]), key)
        require(sorted(x["record"] + "#" + x["ordinal"] for x in rows)
                == sorted(row["sources"].split(",")), key)
        require({x["reason"] for x in rows} == {row["reason"]}, key)
        states = {x["state"] for x in rows}
        require(len(states) == 1, key)
        summary.append(dict(stage=key[0], constant=key[1], type_sha1=key[2], adapter=key[3],
                            profile=row["reason"], records=row["sources"], state=states.pop(),
                            hold=any(x["dependency_review"].startswith("hold") for x in rows)))
    require(not groups, "Unknown groups")
    table(a.out / "requests.tsv", inputs)
    table(a.out / "groups.tsv", summary)
    boundaries = [row for row in inputs if row["state"] != "open"]
    if boundaries:
        table(a.out / "boundaries.tsv", boundaries)
    print("Term receipts", sum(count.values()), "sort boundaries", count["sort_boundary"])
    for name, dataset in (("Requests", inputs), ("Groups", summary)):
        for stage in "12":
            rows = [r for r in dataset if r["stage"] == stage]
            print(name, stage, len(rows), dict(Counter(r["state"] for r in rows)))
    print("Open means one entry rule applied per judgment. No proofs counted.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("catalog", "p4", "replay", "out"):
        parser.add_argument(arg, type=Path)
    main(parser.parse_args())
