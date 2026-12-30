"""Check proof-replay bookkeeping independently of any real library."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools/tv/library"))
from report import check, status  # noqa: E402


class LibraryChecks(unittest.TestCase):
    def setUp(self):
        self.names = {"R": {"refine"}, "T": {"target"}, "S": {"source"}}

    def test_wrong_judgment(self):
        check("R", "refine", "1", self.names)
        with self.assertRaises(ValueError):
            check("R", "target", "1", self.names)

    def test_unregistered_or_closed(self):
        for rule, n in [("answer", "1"), ("refine", "0"), ("refine", "-")]:
            with self.assertRaises(ValueError):
                check("R", rule, n, self.names)

    def test_sealed_side_condition(self):
        check("J", "-", "-", self.names)
        with self.assertRaises(ValueError):
            check("J", "source", "1", self.names)
        self.assertEqual(status({"R": ("refine", "1"), "J": ("sort_boundary", "bad")}),
                         "sort_boundary")

    def test_empty_is_not_open(self):
        with self.assertRaises(ValueError):
            status({})
        with self.assertRaises(ValueError):
            check("R", "sort_boundary", "", self.names)


if __name__ == "__main__":
    unittest.main()
