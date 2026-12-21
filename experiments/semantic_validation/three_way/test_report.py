"""Negative controls for the comparator. No Isabelle build required."""

from pathlib import Path
import tempfile
import unittest

import report


class Comparison(unittest.TestCase):
    def test_types_panic_and_resources(self):
        def run(record, native):
            return report.result(record, record, native)

        self.assertEqual(run((1, 1, "true"), "bool true"), "return")
        self.assertEqual(run((8, -5, "true"), "i8 -5"), "return")
        self.assertEqual(run((2, 1, "true"), "u32 1"), "different")
        self.assertEqual(run((2, 1, "true"), "u8 2"), "different")
        self.assertEqual(run((0, 0, "false"), "panic"), "residual")
        self.assertEqual(run((0, 0, "true"), "panic"), "panic")
        self.assertEqual(run((0, 0, "true"), "bool false"), "different")
        self.assertEqual(run((1, 0, "false"), "bool false"), "residual")
        self.assertEqual(run((14, 0, "false"), "host_timeout"), "fuel")
        self.assertEqual(run((1, 0, "true"), "stack_overflow"), "native_incomplete")
        self.assertEqual(run((15, 0, "false"), "panic"), "stuck")
        self.assertEqual(run((18, 0, "false"), "panic"), "check")
        self.assertEqual(run((19, 0, "false"), "panic"), "parse")

    def test_join(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            record = ["module", "entry", "8", "~5", "true"]
            case = [
                "module",
                "entry",
                "source",
                "stage1",
                "generated",
                "op",
                "i8",
                "op()",
            ]
            report.write(root / "cases.tsv", [case, case])
            report.write(root / "ml.tsv", [record])
            report.write(root / "native.tsv", [["module", "entry", "i8 -5"]])

            def observe(row):
                report.write(root / "rust.tsv", [row])
                return report.compare(temp)[("module", "entry")][-1]

            self.assertEqual(observe(record[:3] + ["-5", "true"]), "return")
            self.assertEqual(observe(record[:-1] + ["false"]), "model_difference")
            self.assertEqual(observe(record[:3] + ["-6", "true"]), "model_difference")
            with self.assertRaises(ValueError):
                observe(["other", *record[1:]])
            with self.assertRaises(ValueError):
                observe([*record[:2], "1", "2", "true"])
            with self.assertRaises(ValueError):
                observe(record[:-1])
            for rows in ([], [record, record]):
                report.write(root / "rust.tsv", rows)
                with self.assertRaises(ValueError):
                    report.compare(temp)


if __name__ == "__main__":
    unittest.main()
