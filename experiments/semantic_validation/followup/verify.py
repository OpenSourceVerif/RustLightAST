"""Fail-closed verifier. From the evidence directory, run with Python 3.10+.
The primary comparison, projections and negative controls have separate keys."""

from pathlib import Path
from collections import Counter
import json
import report as r


def read(path):
    return list(r.rows(path))


def check(test, where):
    if not test:
        raise ValueError(where)


def equal(a, b, where):
    check(a == b, (where, str(a)[:125], str(b)[:125]))


def compare(name, count, diagnostic=False):
    data = r.compare(name)
    equal(len(data), count, name)
    if not diagnostic:
        for key, (_, a, b, c, s) in data.items():
            check(s in ("return", "panic") and a[2] == "true", (name, key, s, a, b, c))
    return data


def primary():
    header, *old = read("baseline/observations.tsv")
    rows = read("rerun/observations.tsv")[1:]
    equal(len(rows), 7862, "primary size")
    before = {(x[2], x[3]): x for x in old}
    equal(len(before), len(rows), "unique keys")
    generated = compare("ground", 742)
    equal(
        set(generated),
        {k for k, v in before.items() if v[0] == "bool_impl"},
        "companion entry set",
    )
    a, b = r.models("panic")
    equal(a, b, "panic replay")
    native = r.keyed("panic/native.tsv", 3)
    equal(set(a), set(native), "native panic keys")
    check(all(v == ["panic"] for v in native.values()), "native panic replay")
    equal(
        set(a),
        {k for k, v in before.items() if v[13] == "panic"},
        "all original panics",
    )
    alloc = r.keyed("panic/allocation.tsv", 3)
    extra = r.keyed("ground/allocation.tsv", 3)
    equal(set(a), set(alloc), "panic measurements")
    equal(set(generated), set(extra), "companion measurements")
    mid = r.keyed("panic/stack-only.tsv", 5)
    equal(set(a), set(mid), "stack only")
    diffs = []
    cases = []
    controls = []
    seen = set()
    for row in rows:
        k = tuple(row[2:4])
        prior = before[k]
        check(k not in seen, k)
        seen.add(k)
        # Timeouts and stack exhaustion can interchange on a different host.
        equal(row[:10] + row[13:], prior[:10] + prior[13:], ("baseline replay", k))
        state = row[13]
        if state == "fuel":
            check(
                row[2] == "fpp_Recursion_Test_export1_" + row[1]
                and row[4] == "f1"
                and row[8:10] == ["fuel", "fuel"]
                and row[12] in ("stack_overflow", "host_timeout"),
                k,
            )
            controls.append(row)
            continue
        check(
            state in ("panic", "return")
            and row[8] == row[9] == row[12]
            and row[10:12] == ["true", "true"],
            k,
        )
        equal(row[12], prior[12], ("native baseline", k))
        if k in generated:
            spec, x, y, v, s = generated[k]
            equal(spec[-1], row[-1], ("body", k))
            equal(
                (r.decode(x), r.decode(y), v, s),
                (row[8], row[9], row[12], state),
                ("replacement", k),
            )
            equal(
                extra[k][0].split()[:3],
                ["panic" if s == "panic" else "returned", "0", "0"],
                ("allocation", k),
            )
            row[0] = row[5] = "generated_instance"
        if state == "panic":
            equal(a[k], (0, 0, "true"), k)
            equal(alloc[k][0].split()[:3], ["panic", "0", "0"], k)
            diffs.append(
                [
                    *k,
                    prior[10],
                    mid[k][-1],
                    row[10],
                    alloc[k][0],
                    extra[k][0] if k in extra else "-",
                ]
            )
        cases.append(row)
    equal(len(controls), 4, "negative controls")
    equal(
        Counter((row[1], row[13]) for row in cases),
        Counter(
            {
                (st, s): n
                for st in ["stage1", "stage2"]
                for s, n in [("return", 3833), ("panic", 96)]
            }
        ),
        "stage totals",
    )
    equal(
        [sum(x[j] == "false" for x in diffs) for j in [2, 3, 4]],
        [190, 12, 0],
        "panic cleanup",
    )
    r.write(
        "panic-comparison.tsv",
        [
            [
                "crate",
                "entry",
                "original_clean",
                "stack_only_clean",
                "closed_clean",
                "native_delta",
                "generated_instance_delta",
            ]
        ]
        + diffs,
    )
    r.write("completed.tsv", [header] + cases)
    r.write("negative-controls.tsv", [header] + controls)
    return before


def witness():
    for name in ["stock_full", "unchanged"]:
        data = read(name + "/witnesses.tsv")[1:]
        equal(len(data), 302, name)
        expected = {(p, n) for p, n, _ in read("baseline/no-witness.tsv")}
        equal({tuple(x[:2]) for x in data}, expected, name)
        equal(
            Counter(x[4].split(":")[0] for x in data),
            Counter({"error[E0277]": 298, "error[E0425]": 4}),
            name,
        )
        table = {
            (p, n): t
            for p, n, t in read(
                ("stockenv" if name == "stock_full" else "originals") + "/inspect.tsv"
            )
        }
        for p, n, t, expr, _, new, same, h1, h2 in data:
            check(
                h1 == h2
                and same == "True"
                and new == "accepted"
                and table[p, n] == t
                and t not in ["no witness", "body", "method", "definition"],
                (name, n, t),
            )
    orig = {(p, n): t for p, n, t in read("baseline/inspect.tsv")}
    stock = {(p, n): t for p, n, t in read("stockenv/inspect.tsv")}
    typed = []
    for d, n, s in read("rerun/parse/screen.tsv") + read("rerun/parse_cfg/screen.tsv"):
        if s != "2":
            continue
        k = "crates/" + d.split("_", 1)[1].replace("_stage", "_s"), n
        changed = orig[k] == "no witness"
        t = (stock if changed else orig)[k]
        check(t not in ("definition", "method", "body", "no witness"), k)
        typed.append([d, n, "extension" if changed else "original", t])
    equal(
        Counter(x[2] for x in typed),
        Counter({"extension": 296, "original": 188}),
        "signature results",
    )
    r.write("signatures.tsv", [["crate", "name", "scope", "witness"]] + typed)


def additional(before):
    raw = compare("deep", 2620, True)
    retry = compare("deep_retry", 16, True)
    chunks = compare("chunks", 18)
    control = compare("prefix", 32)
    for (_, key), (_, a, _, v, s) in control.items():
        n, k = map(int, key.split("_")[-2:])
        equal(v, "u32 " + str(n + k), key)
    equal(
        set(raw),
        {
            k
            for k, row in before.items()
            if row[0] == "broad" and row[5] not in ["nat", "scalar"]
        },
        "non-scalar coverage",
    )
    equal(
        set(retry),
        {
            k
            for k in raw
            if "Guarded_Nullary_Value" in k[0] or k[1].endswith("_tuple_values")
        },
        "retry set",
    )
    deep = dict(raw)
    # Overflow in an observer never counts as a program panic. Check each block
    # against the independently recorded native stream and accept only true.
    for k, v in retry.items():
        if "Guarded_Nullary_Value" in k[0]:
            equal(v[-1], "return", k)
            deep[k] = v
    ref = r.keyed("chunks/expected.tsv", 3)
    equal(set(ref), set(chunks), "overflow entries")
    for k, v in chunks.items():
        check(len(ref[k][0]) >= 128 and set(ref[k][0]) <= set("01"), k)
        equal(v[3], "bool true", k)
        deep[k] = v
    more = compare("extra", 350)
    missing = {(m, f) for m, f, *_ in read("rerun/broad/skipped.tsv")[1:]}
    equal(
        {(v[0][0], v[0][3], v[0][1]) for v in more.values()},
        {(m, f, st) for m, f in missing for st in ("stage1", "stage2")},
        "skipped functions",
    )
    fields = compare("fields", 298)
    probes = compare("probes", 108)
    for k in fields:
        equal(fields[k][-1], before[k][13], k)
    closures = {
        k for k, v in deep.items() if v[-1] == "panic" and before[k][13] == "return"
    }
    equal(len(closures), 18, "closure exceptions")
    equal(
        {(d, k.split("_probe_")[0]) for d, k in probes if "_probe_" in k},
        closures,
        "separate probes",
    )
    for k, v in deep.items():
        if k not in closures:
            equal(before[k][13], v[-1], k)
    out = [
        [
            "group",
            "crate",
            "entry",
            "stage",
            "operation",
            "batch",
            "ML",
            "Rust",
            "native",
            "clean",
            "status",
        ]
    ]
    for name, group in [
        ("deep", deep),
        ("extra", more),
        ("fields", fields),
        ("probes", probes),
    ]:
        allocation = r.keyed(f"alloc-extra/{name}/allocation.tsv", 3)
        equal(
            set(allocation),
            {k for k, v in group.items() if v[-1] == "panic"},
            (name, "extra measurements"),
        )
        for k, value in allocation.items():
            equal(value[0].split()[:3], ["panic", "0", "0"], (name, k))
    summary = {}
    for label, data in [
        ("broad_detail", deep),
        ("fields", fields),
        ("extra", more),
        ("probes", probes),
        ("prefix", control),
    ]:
        for (d, e), (spec, a, b, v, s) in data.items():
            if spec[1] == "stage1":
                peer = d.replace("_stage1", "_stage2").replace("_s1", "_s2")
                equal(data[peer, e][3], v, (label, d, e, "cross-stage"))
            check(
                s in ("return", "panic")
                and a == b
                and a[2] == "true"
                and r.decode(a) == v,
                (label, d, e, v, s),
            )
            batch = label
            if label == "broad_detail":
                batch = (
                    "chunks"
                    if (d, e) in chunks
                    else "deep_retry"
                    if (d, e) in retry
                    else "deep"
                )
            out.append(
                [
                    label,
                    d,
                    e,
                    spec[1],
                    spec[3],
                    batch,
                    r.decode(a),
                    r.decode(b),
                    v,
                    a[2],
                    s,
                ]
            )
        summary[label] = dict(Counter(v[-1] for v in data.values()))
    r.write("extended.tsv", out)
    Path("counts.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(summary)


if __name__ == "__main__":
    witness()
    additional(primary())
    print(
        "Verified all keys, completed outcomes, cleanup, controls and supplementary groups."
    )
