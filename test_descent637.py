from unittest import TestCase

from atlas import numeral
from blocks_bound import named
from descent637 import guards, triangle
from shortlist35 import nf


class OddDescent(TestCase):
    def test_triangle(self):
        for n in range(3, 42, 2):
            self.assertEqual(triangle(n), (4*n*(n-1), 2*n-1))
        with self.assertRaises(ValueError):
            triangle(13, minimum=12)
        with self.assertRaises(AssertionError):
            triangle(12)

    def test_exclusion_and_refusal(self):
        for n in range(3, 110, 2):
            rows = list(guards(n))
            for j, first, second in rows:
                k = max(0, j-2)
                self.assertEqual(first, {0, *range(2*n-1, 2*n-3-2*k, -2)})
                self.assertEqual(second, {0, *range(2*n-3, max(-1, 2*n-5-4*k), -2)})
            self.assertEqual(rows[-1][0], (n+3)//2)
            self.assertTrue(all(1 not in s for _, _, s in rows[:-1]))
            self.assertIn(1, rows[-1][-1])

    def test_input_probe(self):
        # U(U U) = A^[2n] U, even when A is an arbitrary free operator.
        for n in (1, 3, 5):
            u = (numeral(n), 0)
            rhs = u
            for _ in range(2*n):
                rhs = (0, rhs)
            self.assertEqual(nf((u, (u, u))), nf(rhs))
        # A nonnumerical constructor uses the double call on its probe.
        d = named(r"\x\b\c.c (c x) b")
        self.assertEqual(nf((((d, 2), 1), 0)), nf(((0, (0, 2)), 1)))
