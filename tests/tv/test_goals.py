"""P4 checks independent of a particular corpus or historical package name."""

import gzip
import hashlib
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/tv/goals"))
from audit import evidence
from plan import graph, parts


class GoalChecks(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.trace = Path(d.name) / "symbols.tsv"
        self.trace.write_text(
            "type\tSource.list\tM.List\ttype\n"
            "constant\tSource.nil\tM.Nil\tconstructor\n"
            "constant\tSource.cons\tM.Cons\tconstructor\n"
        )
        self.variants = {
            "M::List": [
                ["Nil", "A", "positional"],
                ["Cons", "A", "positional", "A", "::std::boxed::Box<M::List<A>>"],
            ]
        }

    def test_nested(self):
        self.assertEqual(parts("A, Map<B, C>, (X, Y)"), ["A", "Map<B, C>", "(X, Y)"])
        with self.assertRaises(ValueError):
            parts("Map<A, B")
        desc = list(graph(["M::List<(bool, u128)>"], self.variants, self.trace))
        self.assertIn(
            [
                "M::List<(bool, u128)>",
                "Source.list",
                "M::List",
                "Cons",
                "Source.cons",
                "(bool, u128)",
                "::std::boxed::Box<M::List<(bool, u128)>>",
            ],
            desc,
        )
        self.assertEqual(len(desc), 6)

    def test_missing_constructor(self):
        self.variants["M::List"][1][0] = "Cons2"
        self.assertIn("layout", [r[1] for r in graph(["M::List<bool>"], self.variants, self.trace)])

    def test_unverified_numeric_payload(self):
        n = "Rust_Source_BigInt::Int"
        self.variants[n] = [["Int", "", "positional", "Rust_Source_BigInt::Integer"]]
        desc = list(graph([n], self.variants, self.trace))
        self.assertEqual(desc[0][1], "layout")

    def test_unsupported_pointers(self):
        for ty in ("::std::rc::Rc<dyn Fn(A) -> B>", "&mut bool", "&bool"):
            self.assertEqual(list(graph([ty], {}, self.trace))[0][1], "unsupported")

    def test_detect_changed_goal_or_wrong_judgment(self):
        target = self.trace.with_name("example.gz")
        names = [
            "HOL.Trueprop",
            "P4_Contract.p4_spec",
            "TV_Fn_Spec.fn_refinement",
            "P4_Contract.p4_path",
            "Source.f",
            "Bindings.library_a_b",
        ]
        data = b"".join(b"\x060=" + s.encode() + b"\x05" for s in names)
        h = hashlib.sha1(data).hexdigest()
        target.write_bytes(gzip.compress(data))
        row = dict(constant="Source.f", key="a-b")
        self.assertEqual(evidence(target, "R", h, row), hashlib.sha256(data).hexdigest())
        for label, k, r in [
            ("S", h, row),
            ("R", "0" * 40, row),
            ("R", h, dict(row, key="a-c")),
            ("R", h, dict(row, constant="Source.g")),
        ]:
            with self.assertRaises(ValueError):
                evidence(target, label, k, r)


if __name__ == "__main__":
    unittest.main()
