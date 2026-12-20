"""Tests for guarded calls, exact domains, compositional ranks and replay."""

import csv
import gzip
import sys
import unittest
from collections import Counter

import blc
import compose41
import dag38
import diagonal41
import guard41
import hybrid41
import numerals
import round5
import round6
import round10
import round13
import tier35
import wordrank41
from arithmetic import D, I, Z
from census40 import out
from test_round11 import case


class Mathematics(unittest.TestCase):
    def test_guard(self):
        for i, k, p in ((66, 3, 1), (68, 4, 0)):
            v = case(i)
            self.assertEqual(guard41.check(v, k, delay=p), (0, 1))
            self.assertIsNone(guard41.check(v, k, delay=p, budget=2))
            self.assertIsNone(guard41.check(v, k - 1, delay=p))
        self.assertIsNone(guard41.check(case(66), 3, delay=0))
        omega = D, D
        self.assertEqual(guard41.check((omega,), 2), (0, 1))
        self.assertEqual(guard41.check(((omega,),), 2), (1, 1))
        # The cycle is irrelevant when the outer function ignores the argument.
        self.assertIsNone(guard41.check((((Z,), omega),), 2))
        # Self-reproduction under a lambda cannot establish direct divergence.
        u = (((1, 1),),)
        for delay in (0, 1, 2):
            self.assertIsNone(guard41.check(((u, u),), 2, delay=delay))
        # The stored class represents every larger count with the same residue.
        for n in (4, 5, 16, 17, 28, 29):
            self.assertEqual(guard41.check(case(66), n, cap=n + 1, delay=1), (0, 1))

    def test_domains(self):
        self.assertEqual(diagonal41.classify(case(66)), ("+++-", "--", (3, 1, 2, (1, 1))))
        self.assertEqual(diagonal41.classify(case(68)), ("++++-", "--", (3, 2, 12, (0,) * 12)))
        self.assertEqual(diagonal41.classify(case(179))[:2], ("++++-", "--"))
        self.assertEqual(diagonal41.classify(case(213))[:2], ("+++-", "--"))
        self.assertEqual(diagonal41.classify(case(254))[:2], ("++--", "--"))
        self.assertEqual(diagonal41.classify(case(278))[:2], ("++-+", "-+"))
        self.assertIsNone(diagonal41.tail(case(18)))
        f = tier35.simplify(blc.parse("0100011010000001010111001110011100011011010"))
        self.assertEqual(guard41.check(f, 0), (0, 2))
        self.assertEqual(diagonal41.complete(f)[:2], ("-+++", "++"))

    def test_words(self):
        for i in [190, 191, 192, 201, 202, 209, 210, 211, 227, 228, 231, 232]:
            self.assertIsNotNone(compose41.decide(case(i)))
        self.assertEqual(wordrank41.decide(case(104)), (3, (2, 3, 1)))
        for n in range(3):
            self.assertTrue(round6.point(case(104), n))
        op = (0, (((1, (2, 0)),),))
        for i in range(10):
            self.assertEqual(wordrank41.rank(op, (i, 0)), i + 1)
        for t in (D, I, Z, (((1, (0, 0)),),)):
            with self.assertRaises(wordrank41.Outside):
                wordrank41.rank(t, (0,))
        for i in [92, 93, 95, 98]:
            self.assertEqual(hybrid41.decide(case(i)), (0, int(i == 92), -1))

    def test_replay(self):
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(10000)
            data = round13.rows()
            round10.verify(data, round13.proves)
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
        d = round6.resolved(round13.rows())
        seen = Counter()
        for n in range(41, 45):
            with gzip.open(out(n) / "proofs.csv.gz", "rt") as stream:
                for row in csv.DictReader(stream):
                    if row["phase"] != "round13":
                        continue
                    b = row["reduct"]
                    self.assertEqual(
                        d[b], (row["source"], row["always"], row["proof"], int(row["input"]))
                    )
                    seen[b] += 1
        self.assertEqual(seen, Counter(dict.fromkeys(d, 1)))
        self.assertTrue(d.keys().isdisjoint(row[1] for row in round5.remaining()))
        with round13.LEDGER.with_name("cases41.csv").open() as stream:
            cases = list(csv.DictReader(stream))
        self.assertEqual(cases[66]["proof"], "guard")
        self.assertEqual(cases[68]["proof"], "guard")
        self.assertEqual(cases[104]["proof"], "word-rank")

    def test_profiles(self):
        with round13.LEDGER.with_name("domains13.csv").open() as stream:
            data = list(csv.reader(stream))
        self.assertEqual(data, [list(map(str, row)) for row in diagonal41.domains()])
        profiles = {row[0]: row[1:4] for row in data[1:]}
        for i in [66, 68, 179, 213, 254, 278]:
            self.assertIn(blc.encode(case(i)), profiles)
