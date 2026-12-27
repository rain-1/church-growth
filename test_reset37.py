import itertools
import unittest

import blc
import fixed34
import partial_reset
import ranges
import towers
from reset37 import DELAY, OUTER, CLOCK, SQUARE, SEED, PROBE, D, compare, decode, signs


def make(qs, seed):
    t = partial_reset.STEP
    for q in reversed(qs):
        t = q, t
    return ((t, seed),)


class ClockTests(unittest.TestCase):
    def test_exact(self):
        self.assertEqual(ranges.program(36, 8556106), DELAY)
        self.assertEqual(ranges.program(37, 12039625), OUTER)
        self.assertEqual(decode(blc.parse(DELAY)).numerical_tail(), (4,))
        self.assertEqual(blc.parse(DELAY), (((0, partial_reset.STEP), (1,)),))
        self.assertEqual(blc.parse(OUTER), ((0, partial_reset.source(0)[0]),))
        for k, s in [(15487316, SEED), (17285822, SQUARE), (17419800, CLOCK), (17785364, PROBE)]:
            self.assertEqual(ranges.program(37, k), s)
        self.assertEqual(blc.encode(make([0], 0)), D)
        self.assertEqual(blc.encode(make([0], (0, 0))), SEED)
        self.assertEqual(blc.encode(make([0, 0], 0)), SQUARE)
        self.assertEqual(blc.encode(make([(0, 0)], 0)), CLOCK)
        self.assertEqual(decode(blc.parse(PROBE)).numerical_tail(), (0, 2))
        for b in (CLOCK, SQUARE, SEED, D):
            self.assertEqual(decode(blc.parse(b)).numerical_tail(), (0,))
        for b in (CLOCK, SQUARE, SEED, PROBE, D):
            self.assertEqual(decode(blc.parse(b)).above_successor(), b in (CLOCK, SQUARE))
        for a, b in itertools.combinations((CLOCK, SQUARE, SEED, PROBE, D), 2):
            self.assertEqual(signs(a, b), ">><<<<" if (a, b) == (SEED, PROBE) else ">>>>>>")
            self.assertEqual(compare(blc.parse(a), blc.parse(b)),
                             tuple(-x for x in compare(blc.parse(b), blc.parse(a))))

    def test_shift(self):
        for s in (D, OUTER, PROBE, SEED):
            self.assertEqual(signs(DELAY, s), "<<<<>>")
            self.assertEqual(signs(s, DELAY), ">>>><<")
        for s in (CLOCK, SQUARE):
            self.assertEqual(signs(s, DELAY), ">>>>>>")
        for s in (CLOCK, SQUARE, SEED, PROBE):
            self.assertEqual(signs(s, OUTER), ">>>>>>")
        self.assertEqual(signs(OUTER, D), ">>>>>>")

    def test_more(self):
        n = towers.N
        nn = (0, 0)
        a = make([0, nn], 0)
        b = make([nn, 0], 0)
        self.assertEqual(compare(a, b), (0,)*6)
        self.assertEqual(decode(a).count, towers.mul(n, towers.power(n, n)))
        for small, big in [(0, nn), (nn, (0, nn)), ((0, nn), (nn, 0))]:
            self.assertEqual(compare(make([small], big), make([big], small)), (-1,)*6)
            self.assertEqual(compare(make([0], big), make([0], small)), (1,)*6)
            self.assertEqual(compare(make([0], big), blc.parse(PROBE)), (1, 1, -1, -1, -1, -1))
        for f in (fixed34.FIXED, fixed34.EVEN, partial_reset.source(2),
                  make([], 0), make([0], (0,)), make([(0,)], 0), 0):
            self.assertIsNone(compare(f, a))
            self.assertIsNone(decode(f))

    def test_budgets(self):
        partial_reset.identities()
        partial_reset.budgets()
        for x in range(6, 301, 2):
            self.assertGreaterEqual(6 * 2**(x//2-1), x)
            self.assertGreaterEqual(8*x, 2*(x+5)+3)
            self.assertGreaterEqual(2**x*x, 3*x+3)
            self.assertLessEqual(x + x - 1, 2*x)
            if x % 6 == 0:
                self.assertEqual(2*(x//6), x//3)
                if x >= 12:
                    self.assertGreater(x*x//6, x+5)
