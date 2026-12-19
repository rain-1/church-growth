"""Independent controls and examples for the sixth frontier pass."""

import csv
import gzip
import sys
import unittest
from collections import Counter

import blc
import dag38
import forcing41
import induct41
import numerals
import odd41
import round5
import round6
import stacks41
from census40 import out


class Examples(unittest.TestCase):
    def test_examples(self):
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(10000)
            # One example per proof family in the round6 ledger.
            cases = {
                "observations": "00000101011100000011001110101100001100010",
                "countdown": "00010101011010100001010110100000110001010",
                "hybrid": "00000101011100000011000111011000011110110",
                "odd-reversal": "00010101010101101010000001101101001101010",
                "demand": "00010101010110000001011010110101001101010",
                "demand-probe": "00010101100000011001011100110110100011010",
                "demand-dag": "00010101011000000101100111010110100011010",
            }
            ledger = {}
            for row in round6.rows():
                if row["always"] != "open":
                    ledger.setdefault(row["proof"], row)
            for proof, bits in cases.items():
                row = ledger[proof]
                self.assertEqual(row["reduct"], bits, proof)
                g = blc.parse(bits)
                self.assertTrue(
                    round6.proves(
                        g,
                        row["always"],
                        row["proof"],
                        int(row["input"]),
                        tuple(map(int, row["parameters"].split())),
                    ),
                    row,
                )
            # The underlying provers, called directly.
            row = ledger["observations"]
            g = blc.parse(row["reduct"])
            p = tuple(map(int, row["parameters"].split()))
            self.assertEqual(induct41.decide(g, int(row["input"]), len(p) == 3), p)
            self.assertTrue(stacks41.decide(blc.parse(cases["countdown"])))
            self.assertTrue(odd41.rejects(blc.parse(cases["odd-reversal"])))
            self.assertTrue(forcing41.forces(blc.parse(cases["demand"]), 3, 15000, 1, 0))
            self.assertTrue(forcing41.forces(blc.parse(cases["demand-probe"]), 2, 15000, 2, 1))
            self.assertEqual(
                dag38.classify(blc.parse(cases["demand-dag"]), 3, 8, 12, 6000, 8), "div"
            )
            self.assertEqual(
                dag38.classify(blc.parse(cases["hybrid"]), 4, 4, 2, 4200, 4), "+"
            )
        finally:
            sys.setrecursionlimit(old)

    def test_controls(self):
        for row in round6.rows():
            if row["always"] == "open":
                continue
            g = blc.parse(row["reduct"])
            k = int(row["input"])
            if row["always"] == "yes":
                for n in range(7):
                    self.assertIsNot(numerals.concrete(g, n, 600), False, (row, n))
                    self.assertNotEqual(dag38.classify(g, n, 12, 12, 1000), "-", (row, n))
            else:
                self.assertIsNot(numerals.concrete(g, k, 450), True, row)


class Controls(unittest.TestCase):
    def test_ordered_list(self):
        with (round6.LEDGER.parent / "remaining44.csv").open() as stream:
            for saved, calculated in zip(csv.reader(stream), round5.remaining(), strict=True):
                self.assertEqual(saved, list(map(str, calculated)))

    def test_reducts(self):
        import frontier44

        remaining = set(frontier44.cases())
        d = {row["reduct"]: row for row in round6.rows()}
        resolved = round6.resolved(round6.rows())
        self.assertTrue(remaining.isdisjoint(resolved))
        count = Counter()
        for n in range(41, 45):
            with gzip.open(out(n) / "proofs.csv.gz", "rt") as stream:
                for row in csv.DictReader(stream):
                    if row["phase"] != "round6":
                        continue
                    b = row["reduct"]
                    self.assertIn(b, resolved)
                    src, t, r, k = resolved[b]
                    self.assertEqual(
                        (src, row["always"], row["proof"], int(row["input"])), (src, t, r, k)
                    )
                    count[b] += 1
        self.assertTrue(count)
        self.assertEqual(set(count.values()), {1})
        for row in round6.rows():
            self.assertEqual(len(row["reduct"]), 41)
