"""Positive scores contradict a validated protected observation."""
import unittest

import blc
from ait_replay import output
from atlas import numeral
from blocks_bound import named
from fold499 import U
from ranges import program
from shortlist35 import nf
from survive525 import prove
from symbolic import K


class Survival(unittest.TestCase):
    def test_seed(self):
        b = blc.parse(program(38, 29351155))
        self.assertEqual(b, named(r"\m.m (\a\b.a a b (a b)) (\a.m)"))
        self.assertEqual(prove(b), "seal1")
        self.assertIsNone(prove(b, transfer=False))
        self.assertEqual(nf((b, numeral(0))), nf((K, numeral(0))))
        step = named(r"\a\b.a a b (a b)")
        for n in range(1, 5):
            m = numeral(n)
            self.assertEqual(nf((step, (K, m))), iterate(n, m))
        m = numeral(2)
        r = iterate(2, m)
        self.assertEqual(nf((r, m)), numeral(16))

    def test_erasers(self):
        self.assertIsNone(prove(U))
        with self.assertRaises(ValueError):
            prove(0)
        # One protected occurrence may disappear, leaving an exposed numeral.
        for b in (r"\m\x\y.K (x y) (x x)", r"\m\x\y.m x y",
                  r"\m\x\y.K x (x y) y", r"\m.K m (\a.a a)"):
            t = named(b)
            self.assertGreater(output(t, 4), 0)
            self.assertIsNone(prove(t))

    def test_small(self):
        checked = 0
        for bits in range(4, 21):
            for b in blc.generate("bits", bits):
                tag = prove(b)
                if tag:
                    checked += 1
                    start = int(tag[-1])
                    for n in (start, start + 1, start + 4):
                        try:
                            ans = output(b, n, limit=500)
                        except (TimeoutError, RecursionError, ValueError):
                            continue
                        if type(ans) == int:
                            self.assertEqual(ans, 0, (b, n, ans))
        self.assertGreater(checked, 10)


def iterate(p, x):
    for _ in range(p):
        x = (0, x)
    return (x,)
