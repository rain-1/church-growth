import csv
import unittest
from collections import Counter

import blc
import race657 as r
import word_budget33 as w


class PrintedWords(unittest.TestCase):
    def test_direct(self):
        for bits, mode in (("000101100110000110000011000110", "shell"),
                           ("000101100000010110011101101010", "right"),
                           ("000101100001100001100110111010", "marked")):
            t = blc.parse(bits)
            self.assertEqual(w.full_size(t), mode)
            self.assertIsNone(w.full_size(t, 0))

    def test_probes_are_insufficient(self):
        # The returned self-application operator succeeds after a numeral probe.
        for b in ("0000011010", "000100011010011000010110000011010"):
            t = blc.parse(b)
            self.assertTrue(w.prove(t))
            self.assertIsNone(w.full_size(t))
        self.assertIsNone(w.full_size(0))

    def test_ledger(self):
        with (r.OUT / "race32.csv").open() as f:
            data = list(csv.DictReader(f))
        with (r.OUT / "frontier.csv").open() as f:
            self.assertEqual([x["program"] for x in data],
                             [x["program"] for x in csv.DictReader(f)])
        self.assertEqual(Counter(x["status"] for x in data),
                         {"excluded": 42, "primitive": 1, "witness": 1,
                          "below-square": 85, "open": 544})
        for x in data:
            if x["status"] == "open":
                continue
            status, rule, t = r.classify(blc.parse(x["program"]), set())
            self.assertEqual((status, rule, blc.encode(t)),
                             (x["status"], x["rule"], x["proof_term"]))
