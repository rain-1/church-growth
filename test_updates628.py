from unittest import TestCase

from atlas import numeral
from blocks_bound import named
from shortlist35 import nf
from updates628 import SOURCE, STEP, parity, prove, repeat

D = named(r"\x\b\c.c (c b) x")


def tower(a, k, v):
    for _ in range(k):
        v = (a, v)
    return v


class FourthReset(TestCase):
    def test_syntax(self):
        for t in (SOURCE, named(r"\m.m ((m m) (\a.a (\b\c.c (c b) a))) (m m)")):
            self.assertEqual(prove(t), "above-Clock-partial")
        for t in (named(r"\m.m (\a.a (\b\c.c (c a) b)) m"),
                  named(r"\m.m (\a.a (\b\c.c (c b) m)) m"),
                  named(r"\m.m (\a.a (\b\c.c (c b) a)) I"),
                  named(r"\m.m (\a.a (\b\c.c (c b) a)) m m")):
            self.assertIsNone(prove(t))

    def test_identity(self):
        self.assertEqual(nf((STEP, 0)), nf((0, (D, 0))))
        for t in (1, 2):
            n = numeral(t)
            # (D x y) N_t = y^[t^2] x, free x and y.
            self.assertEqual(nf((((D, 1), 0), n)), nf(tower(0, t*t, 1)))
            # (A y) (D x) = (D x y)^[s^2] x, free x and y.
            self.assertEqual(nf((((D, n), 0), (D, 1))),
                             nf(tower(((D, 1), 0), t*t, 1)))

    def test_power(self):
        # Keep x free, M small. Verify the second and third lines of
        # report 628's reduction table without evaluating a closed reset.
        for s in (1, 2):
            m = 1  # independent free parameter to avoid numeral explosion
            a = (D, m)
            u = (numeral(s), a)
            b = (D, u)
            for p in (1, 2, 3):
                power = (numeral(p), a)
                self.assertEqual(nf(((a, 0), power)), nf((tower(a, 2*p, 0), m)))
                self.assertEqual(nf(((b, 0), power)),
                                 nf((tower(a, 2*p+2*s-1, 0), m)))
            self.assertEqual(nf(((a, 1), 0)), nf(((0, (0, 1)), m)))

    def test_parity(self):
        for s in (8, 10, 12, 14, 16, 18, 30, 2**15, 6**12):
            if s < 100:
                parity(s)
            d = {"N": "Z", "Z": "P", "P": "N"}
            self.assertEqual(repeat(d, "P", s*s), "P" if s%3 == 0 else "N")
