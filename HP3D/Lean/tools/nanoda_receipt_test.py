"""Exercise the receipt comparisons on published records and in-memory changes.

These tests need no running checker or export. Use nanoda_milestone.py
with --receipt to reconstruct coverage from the actual export.
"""
import unittest
import zlib

from nanoda_audit import check_verdict, read
from nanoda_milestone import LEAN, PROGRESS, compare_receipt


class ReceiptTest(unittest.TestCase):
    def setUp(self):
        self.record = read(LEAN / "NANODA_INPUT.json")
        self.receipt = read(LEAN / "NANODA_ACCEPTED.json")
        saved = read(PROGRESS)
        self.cp = saved["checkpoint"]
        self.coverage = dict(cp=self.cp, bits=zlib.decompress(bytes.fromhex(self.cp["flags"])),
                             families=saved["families"], checked_roots=saved["checked_roots"])

    def test_original(self):
        check_verdict(self.receipt, self.record, self.cp, 0)
        compare_receipt(self.receipt, self.record, **self.coverage)

    def test_altered_receipt(self):
        for key, value in [
            ("checker_exit", 1),
            ("checkpoints", self.cp["generation"] - 1),
            ("total_checked", 555566),
            ("checked_here", 555566),
            ("delivered_sha256", "0" * 64),
            ("finished", "2026-12-19T22:07:30+00:00"),
            ("manifest", dict(self.receipt["manifest"], source_commit="changed")),
            ("identity", dict(self.receipt["identity"], binary_sha256="changed")),
        ]:
            bad = {**self.receipt, key: value}
            with self.subTest(key=key):
                with self.assertRaises(ValueError):
                    check_verdict(bad, self.record, self.cp, 0)
                with self.assertRaises(ValueError):
                    compare_receipt(bad, self.record, **self.coverage)

    def test_pilot(self):
        pilot = read(LEAN / "NANODA_PILOT.json")
        with self.assertRaisesRegex(ValueError, "receipt inputs"):
            compare_receipt(pilot, self.record, **self.coverage)

    def test_missing_coverage(self):
        for key, value in [
            ("checked_roots", self.coverage["checked_roots"][:-1]),
            ("families", {**self.coverage["families"], "Flex.W1": 60519}),
            ("bits", self.coverage["bits"][:-1] + bytes(1)),
            ("cp", dict(self.cp, links_checked=113973)),
        ]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                compare_receipt(self.receipt, self.record, **{**self.coverage, key: value})


if __name__ == "__main__":
    unittest.main()
