"""Cross-check application and stack proofs, including refusals."""

import csv
import gzip
import sys
import unittest
from collections import Counter

import balance41
import blc
import dag38
import numerals
import orbit41
import round5
import round6
import round10
import round14
import stages41 as st
import transform41 as tr
from arithmetic import D, I, K, M, Z, it
from atlas import numeral
from census40 import out
from symbolic import small
from test_round11 import case
from tier35 import reduce_pass


class Mathematics(unittest.TestCase):
    def test_action(self):
        f = case(81)
        self.assertEqual(tr.decide(f), (8, (0, 12, 4)))
        tower = next(tr.towers(f[0]))
        for n in range(8, 20):
            a = tr.Action(n, 8, 12, 4)
            try:
                trace = []
                self.assertTrue(a.answer(f, tower, trace))
                path, j = trace
                self.assertEqual((j, len(path) - j), (7, 3))
                if n % 3 == 0:
                    for h, v in enumerate(path):
                        x = a.call(a.load(v), a.num)
                        for _ in range(h % 3):
                            self.assertEqual(x[0], "c")
                            x = x[1]
                        self.assertEqual(x[0], tr.N)
            finally:
                a.memo.cache_clear()
        for i in [155, 159, 171]:
            self.assertIsNotNone(tr.decide(case(i)))
        self.assertIsNone(tr.decide(case(66)))

    def test_stages(self):
        self.assertEqual(st.decide(case(86)), (4, (0, 0, 2, 2)))
        self.assertEqual(st.decide(case(83)), (8, (0, 1, 12, 2)))
        shape = next(st.shapes(case(83)))
        plain = st.Table(11, 12, 8, 2, 8)
        self.assertTrue(any(x[0] != "N" for x in plain.solve(shape)))
        for n in range(8, 20):
            table = st.Offset(n, 12, 8, 2, 8)
            self.assertEqual(table.solve(shape), {("N", pow(n, n, 12))})
        # A self-application, a captured outer operand, and arbitrary
        # duplication all invalidate the termination argument.
        for term in (D, (((0, 1),),), (((0, 1), (0, 1)),)):
            with self.assertRaises(st.Outside):
                st.parse(term, (st.X,))
        self.assertIsNone(st.decide(case(68)))

    def test_balance(self):
        for i, rule in {
            167: "undo",
            183: "drop",
            188: "diagonal",
            257: "peel",
            262: "boundary",
            263: "peel",
            264: "slide",
            279: "build",
            315: "echo",
            317: "fixed",
            329: "grow",
            330: "send",
            352: "peel",
        }.items():
            self.assertEqual(balance41.decide(case(i)), rule)
        # Stack producers and consumers must use the same clock product.
        self.assertEqual(balance41.decide((it(((0, I),), it(K, M)),)), "peel")
        self.assertIsNone(balance41.decide((it(((0, I),), it(K, M, (M, M))),)))
        self.assertIsNone(balance41.decide((it(((0, I),), it(K, I)),)))

    def test_diagonal(self):
        self.assertTrue(orbit41.square((((2, (0, 1)), (2,)),)))
        self.assertFalse(orbit41.square((((2, (0, 1)), (1,)),)))
        for i, rule in {
            103: "commute",
            180: "right",
            181: "square",
            182: "suffix",
            243: "pairs",
            244: "odd-pairs",
            246: "binder",
            321: "weight",
            338: "reverse",
        }.items():
            self.assertEqual(orbit41.decide(case(i)), rule)
        for i in [167, 181, 183, 262, 279, 315, 317, 329]:
            for n in range(1, 10):
                # If concrete reduction is affordable, demand literal zero.
                t = (case(i), numeral(n))
                for _ in range(100):
                    if not small(t, 500):
                        break
                    u = reduce_pass(t)
                    if u == t:
                        self.assertEqual(t, Z)
                        break
                    t = u

    def test_replay(self):
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(3000)
            data = round14.rows()
            round10.verify(data, round14.proves)
            for row in data:
                g = blc.parse(row["reduct"])
                if row["always"] == "no":
                    k = int(row["input"])
                    self.assertIsNot(numerals.concrete(g, k, 800), True, row)
                    self.assertNotEqual(dag38.classify(g, k, 16, 12, 1400, 2), "+", row)
                else:
                    for n in range(8):
                        self.assertIsNot(numerals.concrete(g, n, 600), False, row)
                        self.assertNotEqual(
                            dag38.classify(g, n, 12, 12, 1200, 2), "-", row
                        )
        finally:
            sys.setrecursionlimit(old)


class Publication(unittest.TestCase):
    def test_reducts(self):
        d = round6.resolved(round14.rows())
        seen = Counter()
        for n in range(41, 45):
            with gzip.open(out(n) / "proofs.csv.gz", "rt") as stream:
                for row in csv.DictReader(stream):
                    if row["phase"] != "round14":
                        continue
                    b = row["reduct"]
                    self.assertEqual(
                        d[b],
                        (row["source"], row["always"], row["proof"], int(row["input"])),
                    )
                    seen[b] += 1
        self.assertEqual(seen, Counter(dict.fromkeys(d, 1)))
        self.assertTrue(d.keys().isdisjoint(row[1] for row in round5.remaining()))
        with round14.LEDGER.with_name("cases41.csv").open() as stream:
            cases = list(csv.DictReader(stream))
        self.assertEqual(cases[81]["proof"], "actions")
        self.assertEqual(cases[83]["proof"], "stages")
        self.assertEqual(cases[86]["proof"], "stages")
