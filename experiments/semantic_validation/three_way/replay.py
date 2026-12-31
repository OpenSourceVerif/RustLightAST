"""Isolate raw cfg(test) inputs and bounded retries without changing ordinary code."""

from pathlib import Path
import hashlib
import shutil


def writeout(name, source, pairs, trim=False):
    root = Path(name)
    suite = root / "suite"
    suite.mkdir(parents=True)
    manifest = []
    changes = []
    for d, keys in sorted(pairs.items()):
        manifest.append(d)
        dst = suite / d
        shutil.copytree(Path(source) / "suite" / d, dst)
        if trim:
            found = 0
            for path in dst.rglob("*_Assertions.rs"):
                s = path.read_text()
                if not s.startswith("// @isabelle2rust:raw_code_module"):
                    continue
                # Only the four fully test-gated modules in this corpus.
                reviewed = {
                    "CompoundBounds_Assertions.rs": "68967430196daf9e62a28d1afd42f29345dc89e7b4b535051e08b1a82c480a73",
                    "CompoundResidual_Assertions.rs": "4c0d424aa5fdd36558829a86cb48f23421c29e6022f2b794ff5d28740286dfd0",
                    "EtaHygiene_Assertions.rs": "6454ab8ac8c6ce67defe564e42ea6a07def2ede749d74463e7615e439ff3e1ae",
                    "Name_Hygiene_Assertions.rs": "dc9c1e59c5a58ed478012ce240229c00cb3ea06722f7f31bbacaff310c10b7d1",
                }
                if (
                    reviewed.get(path.name)
                    != hashlib.sha256(path.read_bytes()).hexdigest()
                ):
                    raise ValueError(f"unreviewed test module: {path}")
                changes.append(
                    f"{path.relative_to(suite)}\t{hashlib.sha256(path.read_bytes()).hexdigest()}\n"
                )
                path.write_text("")
                found += 1
            assert found
        if keys is not None:
            given = (dst / "names").read_text().splitlines()
            assert keys and set(keys).issubset(given)
            (dst / "names").write_text("".join(k + "\n" for k in given if k in keys))
    (suite / "manifest").write_text("".join(k + "\n" for k in manifest))
    (suite / "inputs.sha256").write_text(
        "".join(
            f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f.relative_to(suite)}\n"
            for f in sorted(suite.rglob("*.rs"))
        )
    )
    if changes:
        (root / "cfg-test.tsv").write_text("".join(changes))
    if Path(source, "cases.tsv").exists():
        lines = Path(source, "cases.tsv").read_text().splitlines(keepends=True)
        selected = [lines[0]]
        for line in lines[1:]:
            d, e, *_ = line.split("\t")
            if d in pairs and (pairs[d] is None or e in pairs[d]):
                selected.append(line)
        (root / "cases.tsv").write_text("".join(selected))


if __name__ == "__main__":
    for src in ["parse", "broad"]:
        ds = {
            p.parent.name: None
            for p in Path(src, "suite").glob("*/*_Assertions.rs")
            if p.read_text().startswith("// @isabelle2rust:raw_code_module")
        }
        writeout(src + "_cfg", src, ds, True)
    ds = {}
    for d, e, mod, st, kind, op, *_ in [
        x.split("\t") for x in Path("broad/cases.tsv").read_text().splitlines()[1:]
    ]:
        if (op, mod) in {
            ("news", "fpp_Highorder_Func_Test_export1"),
            ("tuple_values", "regression_Produced_Container_Argument_Test_export1"),
        }:
            ds.setdefault(d, []).append(e)
    writeout("deeper", "broad", ds)

    writeout(
        "ceiling",
        "broad",
        {d: keys for d, keys in ds.items() if "Produced_Container" in d},
    )
