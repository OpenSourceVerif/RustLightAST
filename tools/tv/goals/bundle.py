"""Scope of typed family goals. Type choices are outside the HOL term language."""

import hashlib
import json

from inventory import lines, require

CLOSED = ("ground", "dynamic")
FAMILIES = ("generic", "method")
FORMED = CLOSED + FAMILIES
TAGS = "RTSAPMLDNJX"


def components(profile):
    return "RTS" if profile in CLOSED else TAGS if profile in FAMILIES else ""


def scope(header, hashes, entry):
    """A proof consumer must discharge the entire tree, including the source direction."""
    ordinal, profile, binders, laws, digest = header
    require(ordinal == entry[0] and profile in FORMED, header)
    require(("ground" if profile in CLOSED else profile) == entry[4], header)
    ids = entry[5].split(",") if entry[5] else []
    args = binders.split(",") if binders else []
    require(len(set(ids)) == len(ids) and [x.partition("=")[0] for x in args] == ids, header)
    require(bool(ids) == (profile in FAMILIES), header)
    require(len(hashes) == len(components(profile)) and all(len(s) == 40 for s in hashes), header)
    require(hashlib.sha1("\t".join(header[:-1] + hashes).encode()).hexdigest() == digest, header)
    output = dict(
        ordinal=ordinal,
        profile=profile,
        codec="term_raw" if profile == "ground" else "term_dag_v1",
        entry=entry[1:4],
        terms=dict(zip(components(profile), hashes)),
    )
    if profile in CLOSED:
        require(not laws, header)
        return dict(output, goal=["and", "R", "T", "S"])
    types = []
    for arg in args:
        v, _, rest = arg.partition("=")
        original, _, qualified = rest.partition(">")
        source, _, sort = original.partition("::")
        same, _, needed = qualified.partition("::")
        require(source == same and source and sort and needed, header)
        types.append(
            dict(
                source=source,
                sort=sort.split("+"),
                model_sort=needed.split("+"),
                target="rust_" + v,
                representation="rep_" + v,
            )
        )
    require(len({t["source"] for t in types}) == len(types), header)
    target = [t["target"] for t in types]
    source = [t["source"] for t in types]
    return dict(
        output,
        types=types,
        dispatch=laws.split(",") if laws else [],
        goal=[
            "and",
            "N",
            "D",
            ["forall", target, ["implies", "A", ["exists_type", source, ["and", "L", "J"]]]],
            ["forall_type", source, ["and", "L", "X"]],
        ],
    )


def records(d, stage):
    entries = list(lines(d / (stage + ".entries")))
    result = list(lines(d / (stage + ".results")))
    require([r[:4] for r in entries] == [r[:4] for r in result], d)
    b = d / (stage + ".binders")
    headers = iter(lines(b) if b.exists() else [])
    for entry, row in zip(entries, result):
        j, c, sha, name, profile, *hashes = row
        if profile not in FORMED:
            require(profile and hashes == ["", "", ""], row)
            yield row, None
            continue
        header = next(headers, None)
        require(header and header[:2] == [j, profile], row)
        yield row, scope(header, hashes, entry)
    require(next(headers, None) is None, d)


def encode(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":")) + "\n"
