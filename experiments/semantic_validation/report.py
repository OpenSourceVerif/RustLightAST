"""Classify every entry. Never turn a missing comparison into a pass."""

import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

out = Path(sys.argv[1]).resolve()
tags = (
    "panic bool u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize "
    "timeout stuck unexpected symbol check parse"
).split()


def formal(tag, v):
    k = tags[int(tag)]
    if k == "bool":
        return "bool " + str(bool(int(v))).lower()
    if 2 <= int(tag) < 14:
        return k + " " + v.replace("~", "-")
    return k


def rows(name):
    return [x.split("\t") for x in (out / (name + ".tsv")).read_text().splitlines()]


r, f = rows("native"), rows("formal")
stats = Counter()
failures = []
by_group = defaultdict(Counter)
keys = [(d, n) for d, n, *_ in r]
if keys != [(d, n) for d, n, *_ in f] or not keys or len(keys) != len(set(keys)):
    raise SystemExit("Missing, duplicate or misaligned outcomes")
with (out / "report.tsv").open("w") as log:
    print("crate", "entry", "rustc", "rustlight", "clean", "status", sep="\t", file=log)
    for (d, n, a), (_, _, t, v, c) in zip(r, f):
        b = formal(t, v)
        if a == "rejected":
            status = "rustc_rejected"
            errors = set(
                re.findall(
                    r"error\[(E\d+)\]", (out / "suite" / d / "compile.log").read_text()
                )
            )
            if d == "fixed_collapsed" and errors == {"E0277"} and b == "check":
                pass
            elif d == "Recursion_Test_stage2" and errors == {"E0614"}:
                pass
            else:
                failures.append((d, n, "unexpected compiler rejection", errors, b))
        elif int(t) > 13:
            status = b
        elif a != b:
            status = "mismatch"
        elif c != "true":
            status = "leak"
        elif b == "panic":
            status = "panic"
        else:
            status = "return"
        print(
            d,
            n,
            a,
            b,
            c if status in {"return", "panic", "leak"} else "-",
            status,
            sep="\t",
            file=log,
        )
        if status not in {"return", "panic", "rustc_rejected"}:
            failures.append((d, n, a, b, status))
        if d == "fixed_collapsed" and a != "rejected":
            failures.append((d, n, "negative control unexpectedly compiled"))
        if d == "original_collapsed" and (a, b) != ("bool false", "bool false"):
            failures.append((d, n, "unexpected blanket-impl control result"))
        stats[status] += 1
        by_group[d][status] += 1

print("Entries", len(keys), dict(stats))
with (out / "groups.tsv").open("w") as log:
    labels = sorted(stats)
    print("crate", *labels, sep="\t", file=log)
    for name, counts in by_group.items():
        print(name, *(counts[label] for label in labels), sep="\t", file=log)
if (out / "screen.tsv").exists():
    screened = rows("screen")
    seen = {d for d, _, _ in screened}
    expected = {d for d, _ in keys if "_stage" in d}
    if seen != expected:
        failures.append(("screen coverage", seen ^ expected))
    print(
        "Declarations, using bool for each type variable",
        dict(
            Counter(
                ["checked", "body_rejected", "bounds_not_met"][int(t)]
                for _, _, t in screened
            )
        ),
    )
    for d, n, t in screened:
        if t == "1" and (
            d != "Recursion_Test_stage2"
            or n.split("::")[-1] not in {"sep0_borrowed", "sep0case_borrowed"}
        ):
            failures.append((d, n, "unexpected body rejection"))
if failures:
    for row in failures:
        print(*row)
    raise SystemExit(1)
