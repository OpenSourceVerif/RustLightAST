"""P4 checks independent of a particular corpus or historical package name."""

import gzip
import hashlib
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/tv/goals"))
from audit import evidence
from bundle import TAGS, scope
from plan import class_bounds, function_shape, graph, parts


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
        for ty in ("&mut bool", "&bool"):
            self.assertEqual(list(graph([ty], {}, self.trace))[0][1], "unsupported")

    def test_higher_order_residual(self):
        inner = "::std::rc::Rc<dyn Fn((B, A)) -> A>"
        outer = f"::std::rc::Rc<dyn Fn(A, {inner}) -> {inner}>"
        self.assertEqual(function_shape(outer), [inner, "A", inner])
        desc = list(graph([outer], {}, self.trace, ["A", "B"]))
        self.assertIn([outer, "callable", "", "", "", inner, "A", inner], desc)
        self.assertIn(["A", "parameter", "", "", ""], desc)
        self.assertIn(["(B, A)", "tuple", "", "", "", "B", "A"], desc)
        self.assertIsNone(function_shape("::std::rc::Rc<dyn FnMut(A) -> B>"))

    def test_where_and_inline_bounds(self):
        r = dict(
            kind="fn", ordinal="1", constant="f", decl="fn f<A: Clone + Equal>(a:A)", bounds=""
        )
        obs = {("f", "A"): ["HOL.equal"]}
        classes = {"HOL.equal": "Equal"}
        for where in ["", " where A: Clone + Equal + 'static"]:
            r["bounds"] = where
            self.assertEqual(class_bounds(r, ["A"], obs, classes), [["1", "A", "HOL.equal"]])
        r["bounds"] = " where A: Clone"
        with self.assertRaises(ValueError):
            class_bounds(r, ["A"], obs, classes)

    def test_model_scope(self):
        terms = [hashlib.sha1(t.encode()).hexdigest() for t in TAGS]
        header = [
            "1",
            "generic",
            "A='a::HOL.type>'a::HOL.equal",
            "A=HOL.equal.equal@M::Equal::equal",
        ]
        entry = ["1", "f", "digest", "M::f", "generic", "A"]

        def signed(h):
            return h + [hashlib.sha1("\t".join(h + terms).encode()).hexdigest()]

        actual = scope(signed(header), terms, entry)
        self.assertEqual(
            actual["goal"][3],
            ["forall", ["rust_A"], ["implies", "A", ["exists_type", ["'a"], ["and", "L", "J"]]]],
        )
        self.assertEqual(actual["goal"][4], ["forall_type", ["'a"], ["and", "L", "X"]])
        self.assertEqual(actual["types"][0]["sort"], ["HOL.type"])
        self.assertEqual(actual["types"][0]["model_sort"], ["HOL.equal"])
        tampered = terms.copy()
        tampered[TAGS.index("M")] = terms[TAGS.index("S")]
        with self.assertRaises(ValueError):
            scope(signed(header), tampered, entry)
        with self.assertRaises(ValueError):
            scope(signed(header), terms, entry[:-1] + ["B"])
        with self.assertRaises(ValueError):
            scope(signed(header), terms, entry[:4] + ["ground", ""])
        with self.assertRaises(ValueError):
            scope(signed(header), terms[:-1], entry)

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
