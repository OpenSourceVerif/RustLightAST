"""Negative checks for joins, scope preservation and contract reuse."""
import hashlib
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/tv/engine"))
from audit_engine import classify, prior, token  # noqa: E402


class EngineChecks(unittest.TestCase):
    def test_three_separate_proofs_need_joint_certificate(self):
        closed = dict.fromkeys("RTS", "proved")
        self.assertEqual(classify("ground", False, closed, True), "joint")
        with self.assertRaises(ValueError):
            classify("ground", False, closed, False)
        with self.assertRaises(ValueError):
            classify("ground", True, closed, True)

    def test_unresolved_execution(self):
        row = dict(R="partial", T="proved", S="proved")
        self.assertEqual(classify("ground", False, row, False), "open")
        with self.assertRaises(ValueError):
            classify("ground", False, row, True)
        row["S"] = "refuted"
        self.assertEqual(classify("ground", False, row, False), "source_refuted")
        row["S"] = "invalid"
        self.assertEqual(classify("ground", False, row, False), "sort_boundary")

    def test_family_cannot_be_replaced_by_its_leaves(self):
        row = dict.fromkeys("RTS", "proved")
        with self.assertRaises(ValueError):
            classify("generic", False, row, True)
        row.update(dict.fromkeys("APMLDNJX", "pending"))
        self.assertEqual(classify("method", False, row, False), "open_family")
        with self.assertRaises(ValueError):
            classify("method", False, row, True)
        del row["X"]
        with self.assertRaises(ValueError):
            classify("generic", False, row, False)

    def test_dependency_order(self):
        order = {("1", "a"): 0, ("2", "a"): 1, ("1", "b"): 2}
        prior(order, ("1", "b"), ("1", "a"))
        for edge in [(("1", "b"), ("1", "b")), (("1", "a"), ("1", "b")),
                     (("1", "b"), ("2", "a")), (("1", "b"), ("1", "missing"))]:
            with self.assertRaises(ValueError):
                prior(order, *edge)

    def test_altered_proposition(self):
        with tempfile.TemporaryDirectory() as work:
            f = Path(work) / "state"
            f.write_bytes(b"goal")
            h = hashlib.sha1(f.read_bytes()).hexdigest()
            token(f, h)
            f.write_bytes(b"other")
            with self.assertRaises(ValueError):
                token(f, h)
