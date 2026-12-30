"""Saturated calls, data requests and the total race in note 600."""
from unittest import TestCase

from atlas import numeral
from blocks_bound import named
from shortlist35 import literal, nf
from symbolic import D, I
from wide600 import BODIES, CROSS, LOW, MID, bounded, calls, depth, prove


def term(rank):
    return named(r"\m." + BODIES[rank])


def times(x, n, y):
    for _ in range(n):
        y = x, y
    return y


class WideControl(TestCase):
    def test_clock(self):
        for s, arity in [(r"\m.m (\a\b.b (a b)) m", 1),
                         (r"\m.m (\a\b.a (a b)) m", 1),
                         (r"\m.m (m (\a\b\c.a c m b)) m", 2),
                         (r"\m.m (\a.a m) (m (\a\b.a (b b)))", 1)]:
            self.assertEqual(calls(named(s)), arity)
        for s in (r"\m.m (\a\b.a a b) m", r"\m.m (\a\b.a (\c.c a)) m",
                  r"\m.m (\a\b.b (a a)) m", r"\m.m (\a\b.b a a) m m",
                  r"\m.m (\a\b.b a (\c.a)) m m", r"\m.m (\a.a (\b\c.c b a)) m",
                  r"\m.m (\a.a (\b\c.c b m)) m", r"\m.m (\a.a a (\b\c.c b a)) m"):
            self.assertIsNone(prove(named(s)), s)

    def test_two_seeds(self):
        x = 0
        reverse = named(r"\b\c.c b")
        for a, b in ((r"b", r"(\c.c b)"), (r"(\c.c b)", r"b")):
            s = named(r"\a\b.b a " + a + " " + b)
            self.assertTrue(bounded((D, s)))
            self.assertEqual(prove((D, s)), MID)
            u, v = x, (reverse, x)
            if a != "b":
                u, v = v, u
            self.assertEqual(nf(((D, s), x)), nf((((x, s), u), v)))
        self.assertEqual(prove(term(8158951)), LOW)

    def test_cross(self):
        a = term(8761854)
        self.assertEqual(prove(a), CROSS)
        for n in range(4):
            self.assertIsNone(literal(nf((a, numeral(n)))))
        for j in range(2, 20):
            for d in range(6):
                self.assertEqual(depth(6*j+d) - (2*j-1), 1 if d >= 4 else -1)
        m = 0
        t = named(r"\m\b\c.c b m"), m
        x = I
        for _ in range(3):
            x = x, t
        self.assertEqual(nf(x), nf(((m, t), m)))
        # H_n = T H_{n-1} requires n positive.
        self.assertEqual(nf(((t, 1), t)), nf(((t, 1), m)))

    def test_other_steps(self):
        w = named(r"\a\b.b (b a)")
        v = named(r"\a\b.a b b")
        x, y = 0, 1
        self.assertEqual(nf(((w, x), w)), nf((w, (w, x))))
        for n in range(1, 8):
            self.assertEqual(nf(((w, x), (numeral(n), y))), times(y, 2*n, x))
            self.assertEqual(nf((times(v, n, v), x)), self.spine(x, n+1))

    @staticmethod
    def spine(x, h):
        t = x
        for _ in range(h):
            t = t, x
        return t
