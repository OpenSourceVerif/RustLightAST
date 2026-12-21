"""Fail closed on missing, extra or duplicate observations. Never pool retries."""

from collections import Counter, defaultdict
from pathlib import Path
import csv
import json
import sys

TAGS = (
    "panic bool u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize "
    "fuel stuck other missing check parse"
).split()


def require(cond, detail):
    if not cond:
        raise ValueError(detail)


def rows(name):
    with Path(name).open(encoding="utf-8", newline="") as f:
        yield from csv.reader(f, delimiter="\t", quoting=csv.QUOTE_NONE)


def keyed(name, width, header=False):
    stream = rows(name)
    if header:
        next(stream)
    data = {}
    for row in stream:
        key = tuple(row[:2])
        require(len(row) == width and key not in data, (name, key))
        data[key] = row[2:]
    require(data, name)
    return data


def models(batch):
    def read(engine):
        result = {}
        for k, (t, v, clean) in keyed(f"{batch}/{engine}.tsv", 5).items():
            t, v = int(t), int(v.replace("~", "-"))
            require(0 <= t < len(TAGS) and clean in ("true", "false"), (batch, k))
            if t == 1:
                require(v in (0, 1), (k, v))
            if t == 0 or t >= 14:
                require(v == 0, (k, t, v))
            result[k] = (t, v, clean)
        return result

    a, b = read("ml"), read("rust")
    require(a.keys() == b.keys(), (batch, a.keys() ^ b.keys()))
    return a, b


def decode(row):
    t, v, _ = row
    if t == 0 or t >= 14:
        return TAGS[t]
    return TAGS[t] + " " + (str(bool(v)).lower() if t == 1 else str(v))


def result(a, b, native):
    if a != b:
        return "model_difference"
    if a[0] >= 14:
        return TAGS[a[0]]
    if not (native == "panic" or native.split()[0] in TAGS[1:14]):
        return "native_incomplete"
    if decode(a) != native:
        return "different"
    if a[0] == 0:
        return "panic"
    return "return" if a[2] == "true" else "residual"


def compare(name):
    a, b = models(name)
    cases = keyed(name + "/cases.tsv", 8, True)
    native = keyed(name + "/native.tsv", 3)
    require(a.keys() == cases.keys() == native.keys(), name)
    return {
        k: (cases[k], a[k], b[k], native[k][0], result(a[k], b[k], native[k][0]))
        for k in cases
    }


def write(name, data):
    with Path(name).open("w", encoding="utf-8", newline="") as f:
        for row in data:
            print(*row, sep="\t", file=f)


def main():
    report = {}
    source = list(rows("allpairs/pairs.tsv"))[1:]
    require(
        source and all(o == t == u == "0" for _, o, t, _, u, _ in source),
        "generation or compilation failed",
    )
    ds = {m + "_" + st for m, *_ in source for st in ("stage1", "stage2")}
    require(len(ds) == 2 * len(source), "duplicate sources")
    report["pairs"] = len(source)
    raw, raw2 = models("parse")
    cfg, cfg2 = models("parse_cfg")
    require(raw == raw2 and cfg == cfg2, "parse disagreement")
    require({d for d, _ in raw} == ds and len(raw) == len(ds), "parse manifest")
    require(all(x[0] in (17, 19) for x in raw.values()), "sentinel collision")
    require(
        set(cfg) == {k for k, x in raw.items() if x[0] == 19},
        "unexpected parse failures",
    )
    require(all(x[0] == 17 for x in cfg.values()), "parse failure under ordinary cfg")
    report["parse"] = {
        "original": len(raw) - len(cfg),
        "test_only_modules": len(cfg),
        "ordinary": len(raw),
    }
    checks = [
        r for batch in ("parse", "parse_cfg") for r in rows(batch + "/screen.tsv")
    ]
    require(
        all(status in ("0", "1", "2") and d in ds for d, _, status in checks),
        "signature probes",
    )
    report["signature_probes"] = {
        stage: dict(Counter(status for d, _, status in checks if d.endswith(stage)))
        for stage in ("stage1", "stage2")
    }
    base = compare("broad")
    without_tests = compare("broad_cfg")
    deeper = compare("deeper")
    require(
        set(without_tests) == {k for k, v in base.items() if v[-1] == "parse"},
        "cfg retry set",
    )
    require(set(deeper) <= set(base), "depth retry set")
    for k, v in without_tests.items():
        require((k[0], "case_sentinel_not_defined_45") in cfg, k)
        require(v[0] == base[k][0] and v[3] == base[k][3], k)
    for k, v in deeper.items():
        require(v[0] == base[k][0] and v[3] == base[k][3], k)
        require(base[k][-1] == "fuel" or v == base[k], k)
    interface = compare("interface")
    interface_cfg = compare("interface_cfg")
    require(
        set(interface_cfg) == {k for k, v in interface.items() if v[-1] == "parse"},
        "interface test-only retry",
    )
    for k, v in interface_cfg.items():
        require(v[0] == interface[k][0] and v[3] == interface[k][3], k)
    borrowed = compare("borrowed")
    ceiling = compare("ceiling")
    require(
        set(ceiling) == {k for k, v in deeper.items() if v[0][3] == "tuple_values"},
        "8192 replay set",
    )
    for k, v in ceiling.items():
        require(v[0] == deeper[k][0] and v[3] == deeper[k][3], k)
        require(deeper[k][-1] == "fuel" or v == deeper[k], k)
    report["ceiling_retry"] = dict(Counter(v[-1] for v in ceiling.values()))
    focused = compare("m1")
    extra = compare("more")
    typed = compare("targeted")
    structure = compare("structure")
    require(
        not (typed.keys() & (focused.keys() | extra.keys())), "duplicate targeted entry"
    )
    reached = defaultdict(set)
    for family, entries in (
        ("broad", base),
        ("m1", focused),
        ("more", extra),
        ("targeted", typed),
        ("structure", structure),
        ("interface", interface),
        ("borrowed", borrowed),
    ):
        for (d, _), ((m, stage, g, *_), *result_row) in entries.items():
            if family in ("m1", "more"):
                m = f"fpp_{m}_export1"
            require(m + "_" + stage in ds, (m, stage))
            reached[m].add("bool_impl" if g == "bool_impl" else "ordinary")
    write(
        "coverage.tsv",
        [["module", "ordinary", "bool_impl"]]
        + [
            [
                m,
                int("ordinary" in reached.get(m, ())),
                int("bool_impl" in reached.get(m, ())),
            ]
            for m, *_ in source
        ],
    )
    report["attempted_pairs"] = len(reached)
    report["without_test_impl"] = sum("ordinary" in s for s in reached.values())
    report["no_call"] = sorted({m for m, *_ in source} - set(reached))
    require(not (focused.keys() & extra.keys()), "duplicate focused entries")
    report["unadjusted"] = dict(Counter(v[-1] for v in base.values()))
    report["skips"] = dict(Counter(r[2] for r in list(rows("broad/skipped.tsv"))[1:]))
    report["broad_pairs"] = len({v[0][0] for v in base.values()})
    report["broad_functions"] = len({(v[0][0], v[0][3]) for v in base.values()})
    report["focused_modules"] = len({v[0][0] for v in (focused | extra).values()})
    report["deep_retry"] = dict(Counter(v[-1] for v in deeper.values()))
    fields = "series stage crate entry operation observation cfg fuel ML Rust clean_ML clean_Rust native status body".split()
    records = [fields]
    summaries = defaultdict(Counter)
    pairs = defaultdict(dict)
    for series, items in (
        ("broad", base | without_tests | deeper | ceiling),
        ("focused", focused | extra),
        ("targeted", typed),
        ("structure", structure),
        ("interface", interface | interface_cfg),
        ("borrowed", borrowed),
    ):
        for (d, key), (case, a, b, rustc, status) in sorted(items.items()):
            module, stage, kind, op, _, body = case
            group = series if series == "broad" else kind
            if module == "regression_Diagnostic_Isolation_Test_export1":
                group = "diagnostic"
            summaries[group, stage][status] += 1
            summaries[group, "both"][status] += 1
            paired_module = (
                d.removesuffix("_s" + stage[-1])
                if series in ("interface", "borrowed")
                else d.replace("_" + stage, "")
            )
            k = (series, paired_module, key)
            require(stage not in pairs[k], k)
            # Borrowed helpers have an intentionally different Rust call expression.
            pairs[k][stage] = (
                case[2:5] if series == "borrowed" else case[2:],
                rustc,
                status,
            )
            records.append(
                [
                    group,
                    stage,
                    d,
                    key,
                    op,
                    kind,
                    "test_off"
                    if (d, key)
                    in (interface_cfg if series == "interface" else without_tests)
                    else "raw",
                    8192
                    if (d, key) in ceiling
                    else 2048
                    if (d, key) in deeper
                    else 512,
                    decode(a),
                    decode(b),
                    a[2],
                    b[2],
                    rustc,
                    status,
                    body,
                ]
            )
    report["observations"] = {
        g + "_" + stage: dict(v) for (g, stage), v in summaries.items()
    }
    cross = Counter()
    for k, pair in pairs.items():
        require(set(pair) == {"stage1", "stage2"}, k)
        c1, n1, s1 = pair["stage1"]
        c2, n2, s2 = pair["stage2"]
        require(c1 == c2, k)
        if s1 in ("return", "panic") and s2 in ("return", "panic"):
            cross["same" if n1 == n2 else "different"] += 1
        else:
            cross["incomplete"] += 1
    report["paired_observations"] = dict(cross)
    report["per_stage"] = {
        st: dict(Counter(row[-2] for row in records[1:] if row[1] == st))
        for st in ("stage1", "stage2")
    }
    report["counts"] = dict(Counter(row[-2] for row in records[1:]))
    write("observations.tsv", records)
    write(
        "unresolved.tsv",
        [fields] + [r for r in records[1:] if r[-2] not in ("return", "panic")],
    )
    text = json.dumps(report, ensure_ascii=False, sort_keys=True, indent=2)
    Path("summary.json").write_text(text + "\n")
    print(text)
    if (
        any(
            r[-2] not in {"return", "panic"}
            and not (
                r[4] == "f1"
                and r[2].startswith("fpp_Recursion_Test_export1_")
                and r[-2] == "fuel"
                and r[-3] in ("stack_overflow", "host_timeout")
            )
            for r in records[1:]
        )
        or cross["different"]
    ):
        sys.exit("investigate discrepancies in observations.tsv")


if __name__ == "__main__":
    main()
