"""Check each exact specialization against rustc in both the original crate and its test companion."""

from pathlib import Path
import csv
import re
import concurrent.futures
import hashlib
import subprocess
import collections
import sys

mode = sys.argv[1]
assert mode in ["stockenv", "originals"]
stock = mode == "stockenv"
out = Path("stock_full" if stock else "unchanged")
out.mkdir(exist_ok=True)


def rows(file):
    return list(csv.reader(open(file), delimiter="\t"))


wanted = rows("baseline/no-witness.tsv")
found = {(p, n): w for p, n, w in rows(Path(mode) / "inspect.tsv")}


def ident(src, n, w):
    if n[0] == "@":
        m, recv, fn = n[1:].split("/")
        trait, op = fn.split("::")
        expr = (
            "<"
            + m
            + "::"
            + re.sub(r"\b[A-Z]\b", w, recv)
            + " as "
            + m
            + "::"
            + trait
            + ">::"
            + op
        )
    else:
        m, op = n.split("::")
        expr = n
    f = src / (m + ".rs")
    text = f.read_text()
    m = re.search(r"\bfn\s+" + op + r"\b\s*(?:<([^>]+)>)?[^{;]*\{", text)
    assert m is not None, (f, op)
    ep = m.end()
    b = 1
    while b:
        b += (text[ep] == "{") - (text[ep] == "}")
        ep += 1
    if m[1]:
        expr += "::<" + ",".join([w] * len(m[1].split(","))) + ">"
    body = re.sub(r"\s+", "", text[m.start() : ep])
    return expr, hashlib.sha256(body.encode()).hexdigest()


def probe(pair):
    i, (p, n, why) = pair
    w = found[p, n]
    assert why == "no witness" and w not in (
        "no witness",
        "body",
        "definition",
        "method",
    )
    row = [p, n, w]
    hashes = []
    for f in ["layer" if stock else "layer/regenerated", mode]:
        src = Path(f, p, "src")
        name = f.split("/")[-1]
        expr, sha = ident(src, n, w)
        hashes.append(sha)
        if len(hashes) == 1:
            row.append(expr)
        else:
            assert expr == row[-2], (n, expr, row)
        code = (
            (src / "lib.rs").read_text()
            + "\npub fn check_witness() { let _ = "
            + expr
            + "; }\n"
        )
        proc = subprocess.run(
            [
                "rustc",
                "--edition=2024",
                "--crate-type=lib",
                "--crate-name",
                "witness",
                "--emit=metadata",
                "-A",
                "warnings",
                "-",
                "-o",
                str((out / f"probe_{i}.rmeta").resolve()),
            ],
            input=code,
            cwd=src,
            text=True,
            capture_output=True,
            timeout=90,
        )
        (out / f"probe_{i}.rmeta").unlink(missing_ok=True)
        err = "accepted" if proc.returncode == 0 else proc.stderr.splitlines()[0]
        if proc.returncode:
            (out / f"{i}_{name}.log").write_text(proc.stderr)
        row.append(err)
    return row + [str(hashes[0] == hashes[1])] + hashes


with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
    data = list(pool.map(probe, enumerate(wanted)))
header = "path\tdefinition\ttype\tprobe\tnative_original\tnative_companion\tsame_tokens\toriginal_sha256\tcompanion_sha256\n"
(out / "witnesses.tsv").write_text(
    header + "".join("\t".join(row) + "\n" for row in data)
)
for i in [2, 4, 5, 6]:
    print(i, collections.Counter(row[i].split(":")[0] for row in data).most_common(5))
