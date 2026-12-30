"""Positive and negative controls for the new growth comparisons."""
from functools import cache
from unittest import TestCase

import blc
from atlas import numeral
from blocks_bound import named
import factory515
import frontier597 as f
import pair596 as p
from shortlist35 import nf, literal
import wheel598 as w


@cache
def trees(k):
    if k == 1:
        return (0,)
    return tuple((a, b) for i in range(1, k)
                 for a in trees(i) for b in trees(k-i))


def operators(k):
    if k == 0:
        yield p.STEP
    for i in range(1, k+1):
        for factor in trees(i):
            for op in operators(k-i):
                yield factor, op


class Growth(TestCase):
    def test_clocks(self):
        for k in range(2, 6):
            sources = {((op, seed),) for i in range(1, k)
                       for op in operators(i) for seed in trees(k-i)}
            self.assertEqual(len(sources), p.path_count(k))
            for t in sources:
                self.assertEqual(len(blc.encode(t)), 29+4*k)
                for n in (0, 1):
                    hit = literal(nf((t, numeral(n))))
                    self.assertEqual(p.rounds(t, n), "miss" if hit is None else hit)
                self.assertEqual(p.rounds(t, 3), "miss")
                self.assertEqual(p.rounds(t, 1000, 100), 100)
                self.assertGreaterEqual(p.rounds(t, 2), 1)
        self.assertIsNone(p.rounds(w.P, 6))

    def test_grades(self):
        proofs = dict.fromkeys(f.RULES, "")
        proofs.update(force="bound", capture="A", alternate="other")
        self.assertEqual(f.grade(proofs), [])
        proofs.update(capture="B0", alternate="probe")
        self.assertEqual(set(f.grade(proofs)), {"capture", "alternate"})
        self.assertTrue(factory515.prove(named(r"\m.m m"), data_only=True))
        for t in (p.SOURCE, named(r"\m.m (\x.x (\a\b.b a x)) m"),
                  named(r"\m.m (\x.x (\a\b.b a m)) m")):
            self.assertIsNone(factory515.prove(t, data_only=True))

    def test_wheel(self):
        for n in range(120):
            self.assertEqual(w.outcome(w.P, n), "numeral" if n >= 7 and n % 6 == 1
                             else "diverge" if n % 6 == 3 else "miss")
            self.assertEqual(w.outcome(w.Q, n), "numeral" if n >= 5 and n % 6 in (1, 5)
                             else "miss")
        self.assertIsNone(w.outcome(p.SOURCE, 7))

    def test_archive(self):
        data = f.ledger(f.DEST / "profiles35.csv")
        self.assertEqual([r["scores35"] for r in data].count(""), 15)
        self.assertEqual([r["scores35"] for r in data].count("0=0"), 5)
        self.assertEqual([r["rank"] for r in data if r["scores35"] == "1=1"], ["4593776"])
        with self.assertRaises(ValueError):
            f.solve(dict(data[0], bits="35", term="bad display"))
        with self.assertRaises(ValueError):
            f.solve(dict(data[0], bits="35", rank="0"))
