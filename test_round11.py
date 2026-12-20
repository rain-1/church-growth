"""Cross-check tower certificates against earlier tabulations and direct reductions."""

import csv
import gzip
import sys
import unittest
from collections import Counter

import blc
import dag38
import drain41
import levels41 as lv
import numerals
import odd41
import round5
import round6
import round10
import round11
import strict41
from arithmetic import KM, I, M, R, it
from census40 import out
from higher import TRAIL


def case(i):
    return blc.parse(round6.rows()[i]["reduct"])


class Mathematics(unittest.TestCase):
    def test_nine(self):
        f = case(9)
        self.assertEqual(f, ((((it(TRAIL, M), M), KM), M),))
        (_, b, s), finish = next(lv.split(f[0]))
        for odd in (0, 1):
            model = lv.Model(lv.parse(b, (lv.OLD, lv.N)), lv.parse(s, (lv.N,)), odd, 7, 4, 3)
            # Check all heights, even the ones the original clock cannot reach.
            self.assertEqual(model.solve(finish, range(1, 11)), dict.fromkeys(range(1, 11), "+"))
        # Dropping the constant probe restores the counterexample at five.
        bad = (((it(TRAIL, M), M), M),)
        self.assertEqual(dag38.classify(bad, 5, 20, 12, 10000, 2), "-")
        self.assertNotEqual((lv.decide(bad) or [None])[0], "yes")

    def test_clock(self):
        for n in range(2, 30):
            for m in (1, 2, 4):
                self.assertEqual(lv.height([(M, M), M], n, 7, m), 7 + (pow(n, n, m) * n - 7) % m)
        with self.assertRaises(lv.Outside):
            lv.parse(((0, 0),), (lv.OLD, lv.N))
        self.assertEqual(lv.parse((1,), (lv.OLD, lv.N)), ("k", lv.OLD))

    def test_consumers(self):
        for i, r in [
            (38, "weight"),
            (64, "wave"),
            (204, "partial"),
            (233, "append"),
            (280, "compose"),
            (285, "delay"),
            (286, "inverse"),
            (291, "rank"),
            (294, "strip"),
        ]:
            self.assertEqual(drain41.decide(case(i)), r)
        self.assertIsNone(drain41.decide((it(((0, I),), it(R, M), (M, M)),)))
        self.assertIsNone(drain41.decide((it(I, it(R, M)),)))

    def test_negative(self):
        for i in [26, 306, 316, 356]:
            self.assertTrue(odd41.eta_obstruction(case(i)))
        # Rejecting all expressions that contract to I would misclassify C1.
        self.assertFalse(odd41.eta_obstruction(((((1, 0),),),)))
        for t in strict41.tables():
            for r in t:
                self.assertTrue(all(r[v] == v for v in r))
        self.assertEqual(strict41.decide(case(158))[:2], ("strict", 3))
        self.assertEqual(strict41.decide(case(173))[:2], ("strict", 3))
        self.assertEqual(strict41.decide(case(186))[:2], ("strict-probe", 2))

    def test_replay(self):
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(10000)
            data = round11.rows()
            round10.verify(data, round11.proves)
            for row in data:
                g = blc.parse(row["reduct"])
                if row["always"] == "no":
                    k = int(row["input"])
                    self.assertIsNot(numerals.concrete(g, k, 800), True, row)
                    self.assertNotEqual(dag38.classify(g, k, 16, 12, 1400, 2), "+", row)
                else:
                    for n in range(8):
                        self.assertIsNot(numerals.concrete(g, n, 600), False, row)
                        self.assertNotEqual(dag38.classify(g, n, 12, 12, 1200, 2), "-", row)
        finally:
            sys.setrecursionlimit(old)


class Publication(unittest.TestCase):
    def test_cases(self):
        with round11.LEDGER.with_name("cases41.csv").open() as stream:
            saved = list(csv.reader(stream))
        self.assertEqual(saved, [list(map(str, row)) for row in round11.original_cases()])
        self.assertEqual([int(row[0]) for row in saved[1:]], list(range(359)))
        self.assertEqual(saved[10][1], blc.encode(case(9)))
        self.assertEqual(saved[10][3:6], ["yes", "11", "levels"])

    def test_reducts(self):
        d = round6.resolved(round11.rows())
        seen = Counter()
        for n in range(41, 45):
            with gzip.open(out(n) / "proofs.csv.gz", "rt") as stream:
                for row in csv.DictReader(stream):
                    if row["phase"] != "round11":
                        continue
                    b = row["reduct"]
                    self.assertEqual(
                        d[b], (row["source"], row["always"], row["proof"], int(row["input"]))
                    )
                    seen[b] += 1
        self.assertEqual(seen, Counter(dict.fromkeys(d, 1)))
        self.assertTrue(d.keys().isdisjoint(row[1] for row in round5.remaining()))
