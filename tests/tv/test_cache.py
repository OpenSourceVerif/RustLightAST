"""Integration checks against real Isabelle, Cargo and RustLight. Preserve the run."""
import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/tv"))
import verify as tv


def run(root):
    cache = root / "cache"
    cache.mkdir()
    tools, optimizer = tv.prepare(root, cache)
    leaf = root / "Leaf.thy"
    leaf.write_text('''theory Leaf imports "Rust.Rust_Base_Setup" begin
definition bit :: "bool => bool" where "bit x = x"
end
''')
    (root / "Middle.thy").write_text("theory Middle imports Leaf begin end\n")
    source = root / "Top.thy"
    source.write_text('''theory Top imports Middle begin
(* export_code ghost in Rust *)
text \\<open>export_code ghost in Rust\\<close>
definition wrap :: "bool => bool" where "wrap x = bit x"
export_code wrap in Rust module_name Same file_prefix chosen
export_code wrap in Rust module_name Same
end
''')

    def build(tag, expected, flags=None, previous=None):
        folder = root / tag
        folder.mkdir()
        s1 = tv.stage1(source, folder, cache, tools, previous)
        entries = tv.inventory(folder, source, s1)
        assert list(entries) == ["code/chosen", "code/export1"], entries
        assert all([e["constant"] for e in group] == ["Top.wrap"] for group in entries.values())
        assert set(s1["dependencies"]) == {str(root / name) for name in ("Leaf.thy", "Middle.thy", "Top.thy")}
        s2 = tv.stage2(folder, cache, previous, "code/chosen", s1, optimizer, flags or ["--hol-values"])
        actual = (s1["cache"], s2["cache"])
        print(tag, *actual, flush=True)
        assert actual == expected, (actual, expected)
        return folder

    cold = build("cold", ("missing", "upstream_rebuilt"))
    warm = build("warm", ("hit", "hit"), previous=cold)
    assert tv.tree(cold / "stage1") == tv.tree(warm / "stage1")
    build("options", ("hit", "missing"), ["--hol-values", "--disable-borrow"])
    tools["checker"] = "different-checker"
    build("checker", ("hit", "hit"))
    # Corrupt independent copies, leaving the reference artifacts unchanged.
    def broken(name, info, file):
        folder = root / name
        shutil.copytree(cold, folder)
        path = folder / info
        rec = json.loads(path.read_text())
        origin = folder / Path(rec["origin"]).relative_to(cold)
        rec["origin"] = str(origin)
        tv.write(path, rec)
        (origin / file).write_text("wrong\n")
        return folder

    bad2 = broken("bad2", "stage2/code/chosen/receipt.json", "src/lib.rs")
    repaired = build("repair2", ("hit", "artifact_changed"), previous=bad2)
    assert tv.tree(cold / "stage2/code/chosen/pkg") == tv.tree(repaired / "stage2/code/chosen/pkg")
    bad1 = broken("bad1", "stage1.json", "code/chosen/src/lib.rs")
    repaired = build("repair1", ("artifact_changed", "upstream_rebuilt"), previous=bad1)
    assert tv.tree(cold / "stage1") == tv.tree(repaired / "stage1")
    leaf.write_text(leaf.read_text().replace("bit x = x", "bit x = (~ x)"))
    changed = build("indirect", ("inputs_changed", "upstream_rebuilt"))
    assert tv.tree(changed / "stage1/code/chosen") != tv.tree(cold / "stage1/code/chosen")
    source.write_text(source.read_text().replace("wrap x = bit x", "wrap x = x"))
    build("direct", ("missing", "upstream_rebuilt"))
    print("PASS", root)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=Path, default=tv.WORK / "runs")
    opts = parser.parse_args()
    run(Path(tempfile.mkdtemp(prefix="tv-cache.", dir=opts.runs.resolve())))
