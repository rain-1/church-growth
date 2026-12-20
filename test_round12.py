"""Controls for the two-argument rules, the application tables and the census."""

import csv
import gzip
import sys
import unittest
from collections import Counter

import arrows41
import blc
import dag38
import nested41
import numerals
import parity41
import pull41
import round5
import round6
import round10
import round12
import spine41
import tier35
from arithmetic import I, M, it
from census40 import out
from test_round11 import case


class Mathematics(unittest.TestCase):
    def test_pair(self):
        for i, b in [(18, (((0, 2), 1), 0)), (19, (((1, 2), 0), 0))]:
            self.assertEqual(case(i), (((it((((b,),),), M), M), M),))
        self.assertTrue(arrows41.prove(case(18)))
        self.assertFalse(arrows41.decide(case(19)))
        self.assertIsNone(spine41.decide(case(18)))
        self.assertEqual(spine41.decide(case(19)), (4, (2, 4)))
        for n in range(3):
            self.assertTrue(round6.point(case(19), n))
        self.assertFalse(arrows41.prove(case(18), limit=0))

    def test_spine(self):
        def tower(r, a=M, count=M):
            b = (1, 2)
            for _ in range(r):
                b = b, 0
            return (((it((((b,),),), M, count), a), M),)

        self.assertIsNone(spine41.decide(tower(1)))
        self.assertEqual(spine41.decide(tower(2, I))[0], 5)
        self.assertEqual(spine41.decide(tower(2, M, (M, M)))[0], 2)
        for r in range(3, 10):
            self.assertEqual(spine41.decide(tower(r))[0], 3)

        # Expand a bounded prefix using the elementary word rules.
        # Each leading 0 can have a different index q >= 2.
        for r in range(2, 6):
            for q in range(2, 7):
                for i in range(1, 6):
                    word = [0, i, i, 9]
                    _, a, b, c = word
                    word = [b] + [a - 1] * (1 + r * (q - 1)) + [c] * r
                    while word[0]:
                        h, a, b, *rest = word
                        word = [a, h - 1] + [b] * r + rest
                    while word[1] == 0:
                        word.pop(0)
                    self.assertEqual(word[-r:], [9] * r)
                    if i == 1:
                        self.assertEqual(word, [0] + [9] * r)
                    else:
                        self.assertEqual(
                            word[1:-r], [i - 1] * (1 + r * (q - 1) + r - 2 + 2 * (i - 1) * (r - 1))
                        )

    def test_tables(self):
        self.assertTrue(parity41.check())
        self.assertEqual(parity41.decide(case(47)), (0,))
        self.assertIsNone(parity41.decide(case(19)))
        for i in (94, 107, 108, 111, 147, 206, 217, 237, 336, 341, 342, 345):
            self.assertEqual(arrows41.decide(case(i)), (2, 0, 1))
        for i in (77, 79, 80):
            self.assertIsNotNone(pull41.decide(case(i)))
        # The right operand depends on the state, so moving it is invalid.
        self.assertFalse(list(pull41.rewrites(case(83)[0])))
        for i, n in [(70, 3), (328, 2)]:
            self.assertEqual(nested41.decide(case(i)), (n, (1, 2, 0)))
            self.assertIsNone(nested41.check(case(i), n, nested41.tables()[2], budget=1))

    def test_positive_tail(self):
        src = blc.parse("0100011010000001010111001110011100011011010")
        g = (((((1, (1, (1, (1,)))), 1), 0),),)
        self.assertEqual(src, (((0, 0),), g))
        f = tier35.simplify(src)
        self.assertEqual(f, ((((g, (g, (g, (1,)))), g), 0),))
        self.assertTrue(arrows41.prove(f))
        self.assertTrue(round6.point(f, 1))
        # Neither the arrow proof nor an input-one check covers zero.
        self.assertFalse(round12.proves(f, "yes", "arrow", 2, (0,)))

    def test_replay(self):
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(10000)
            data = round12.rows()
            round10.verify(data, round12.proves)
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
    def test_reducts(self):
        d = round6.resolved(round12.rows())
        seen = Counter()
        for n in range(41, 45):
            with gzip.open(out(n) / "proofs.csv.gz", "rt") as stream:
                for row in csv.DictReader(stream):
                    if row["phase"] != "round12":
                        continue
                    b = row["reduct"]
                    self.assertEqual(
                        d[b], (row["source"], row["always"], row["proof"], int(row["input"]))
                    )
                    seen[b] += 1
        self.assertEqual(seen, Counter(dict.fromkeys(d, 1)))
        self.assertTrue(d.keys().isdisjoint(row[1] for row in round5.remaining()))
        with round12.LEDGER.with_name("cases41.csv").open() as stream:
            cases = list(csv.DictReader(stream))
        self.assertEqual(cases[18]["proof"], "arrow")
        self.assertEqual(cases[19]["proof"], "spine")
        self.assertEqual(cases[47]["proof"], "parity")
