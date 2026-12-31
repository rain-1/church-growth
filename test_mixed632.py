from unittest import TestCase

from atlas import numeral
from blocks_bound import named
from mixed632 import N, P, SOURCE, W, pair, synthesize, verify
from shortlist35 import nf

D = named(r"\x\b\c.c (c x) b")


def apply_many(x, p, y):
    for _ in range(p):
        y = (x, y)
    return y


class Mixed(TestCase):
    def test_interchange(self):
        self.assertEqual(SOURCE, named(r"\m.m (\a.a (\b\c.c (c a) b)) m"))
        for t in (1, 2, 3):
            self.assertEqual(nf((((D, 1), 0), numeral(t))),
                             nf(apply_many(1, t*t, 0)))
        self.assertNotEqual(nf((((D, 1), 0), numeral(2))),
                            nf(apply_many(0, 4, 1)))

    def test_two_copies(self):
        # Q(A x) = (x^[2r] M) x with x free.
        for n in (1, 2):
            m = numeral(n)
            y = ((D, m), 0)
            self.assertEqual(nf((y, (y, m))), nf((apply_many(0, 2*n**(n*n), m), 0)))
        # (D_U b) M = A^[n^3] b with A, b free.
        for n in (2, 3):
            u = (numeral(n), 1)
            self.assertEqual(nf((((D, u), 0), numeral(n))), nf(apply_many(1, n**3, 0)))

    def test_saturation(self):
        table, _ = synthesize()
        self.assertEqual(verify(table), 463)
        self.assertNotIn(P, pair(table, -W))
        with self.assertRaises(ValueError):
            synthesize(use_laws=False)

    def test_corruption(self):
        table, _ = synthesize()
        table[W, N].remove(2)
        with self.assertRaises(AssertionError):
            verify(table)
        table, _ = synthesize()
        table[-W, N].add(P)
        table[-W, P].add(P)
        with self.assertRaises(ValueError):
            verify(table)

    def test_even_levels(self):
        # Open variables M, U and parent x. W_j = D_U x.
        m, u, x, y = 0, 1, 2, 3
        a, b = (D, m), (D, u)
        self.assertEqual(nf(((a, x), y)), nf(((y, (y, m)), x)))
        self.assertEqual(nf(((b, x), y)), nf(((y, (y, u)), x)))
        for n in (2, 4):
            u = (numeral(n), a)
            self.assertEqual(nf(((a, x), u)), nf((apply_many(a, 2*n, m), x)))
            self.assertEqual(nf((((D, u), x), u)), nf((apply_many(a, 2*n, u), x)))

    def test_descent_dependencies(self):
        # Square E allows V_e O_d with e <= E and d < E. After one
        # transposition (or two at e=E) all calls fit the smaller square.
        for top in range(2, 82, 2):
            for d in range(1, top, 2):
                if d == 1:  # V_1 has the special row.
                    continue
                self.assertLessEqual(d-1, top-2)
                for e in range(2, top+1, 2):
                    left, right = d-1, e-1
                    if e == top:
                        left, right = right-1, left-1
                    self.assertTrue(2 <= left <= top-2)
                    self.assertTrue(1 <= right < top-2)
            self.assertEqual(len(range(2*top-1, 0, -2)), top)
