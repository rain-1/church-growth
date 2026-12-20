"""Cross-check strict output, raw divergence, and the published frontier."""

import csv
import gzip
import sys
import unittest
from collections import Counter

import blc
import dag38
import demand_table as dt
import numerals
import ranges
import reversal41
import round5
import round6
import round10
from arithmetic import KM, D, I, M, R, Z, it
from census40 import out

FIVE = "00010101010101100000011011010100000101010"


class Mathematics(unittest.TestCase):
    def test_return_times(self):
        for q, periods in [(0, [3, 3, 3]), (1, [2, 2, 2]), (4, [3, 2, 4])]:
            rows = reversal41.orbits(q)
            for i in range(3, 19):
                self.assertEqual(len(rows[i]), periods[i % 3])
        f = blc.parse(FIVE)
        self.assertTrue(reversal41.decide(f))
        for n in range(160):
            self.assertEqual(dag38.classify(f, n, 180, 12, 50000, 6), "+", n)
        self.assertFalse(reversal41.decide(((it(R, M), M),)))

    def test_stack_variants(self):
        tower = it(R, M)
        for t in (M, (M, M)):
            for arg in (Z, I, KM, M, (M, M)):
                b = ((tower, t), arg)
                for _ in range(4):
                    if reversal41.decide((b,)):
                        for n in range(16, 45):
                            self.assertEqual(dag38.classify((b,), n, 50, 12, 50000, 6), "+", (b, n))
                    b = (b, M)

    def test_delayed(self):
        for table in dt.tables():
            for i in range(6):
                self.assertEqual(table[dt.Q][i], table[dt.A][table[dt.A][i]])
        # A lambda hiding Omega is a WHNF. The proof needs an argument.
        omega = (D, D)
        self.assertIsNone(dt.decide((I,), 2))
        self.assertEqual(dt.decide((omega,), 2)[0], 0)
        self.assertEqual(dt.decide(((omega,),), 2)[0], 1)
        self.assertIsNone(dt.decide((((I,), omega),), 2))

    def test_small(self):
        for n in range(4, 20):
            for f in ranges.terms(n, 0, ranges.size(n)):
                if dt.decide(f, 2):
                    self.assertIsNot(numerals.concrete(f, 2, 500), True, f)

    def test_replay(self):
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(10000)
            data = round10.rows()
            round10.verify(data)
            for row in data:
                g = blc.parse(row["reduct"])
                if row["always"] == "no":
                    self.assertIsNot(numerals.concrete(g, int(row["input"]), 600), True, row)
                else:
                    for n in range(8):
                        self.assertIsNot(numerals.concrete(g, n, 600), False, row)
        finally:
            sys.setrecursionlimit(old)


class Publication(unittest.TestCase):
    def test_reducts(self):
        d = round6.resolved(round10.rows())
        seen = Counter()
        for n in range(41, 45):
            with gzip.open(out(n) / "proofs.csv.gz", "rt") as stream:
                for row in csv.DictReader(stream):
                    if row["phase"] != "round10":
                        continue
                    b = row["reduct"]
                    self.assertEqual(
                        d[b], (row["source"], row["always"], row["proof"], int(row["input"]))
                    )
                    seen[b] += 1
        self.assertEqual(seen, Counter(dict.fromkeys(d, 1)))
        self.assertTrue(d.keys().isdisjoint(row[1] for row in round5.remaining()))
