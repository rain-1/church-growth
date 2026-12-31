from unittest import TestCase

from atlas import numeral
from blocks_bound import named
from even647 import E, N, O, SOURCE, adjacent, band, cell, check, column, finish, verdict
from ranges import program
from shortlist35 import nf
from square635 import product


def copies(f, k, x):
    for _ in range(k):
        x = f, x
    return x


class EvenSquare(TestCase):
    def test_syntax(self):
        self.assertEqual(program(37, 13772261), SOURCE)
        for n in range(150):
            label = verdict(SOURCE, n)
            self.assertEqual(label == "numerical-647", n >= 10 and n % 6 in (0, 4))
            self.assertEqual(label == "no-full-644b", n >= 10 and n % 6 == 2)
            self.assertEqual(verdict("00"+SOURCE, n), "unknown")

    def test_beta(self):
        # Keep the two parents as distinct free variables. Only test
        # open equalities, never normalize an actual high square here.
        g = named(r"\m\a\b.b (b m a)")
        for n in (2, 3):
            m = numeral(n)
            x, y = ((g, m), 1), ((g, m), 0)
            self.assertEqual(nf((x, m)), (copies(2, n**(n+1), 0),))
            self.assertEqual(nf((x, y)), nf((y, copies(0, n**(n+1), 1))))
            for p in (2, 4):
                # The power identity specializes with y arbitrary.
                q = (copies(1, p, 0),)
                self.assertEqual(nf((x, q)), nf(copies(0, p, (copies(0, p, m), 1))))

    def test_band(self):
        check()
        for r in (0, 1):
            for i in range(23, 200):
                for d in range(-4, 6):
                    self.assertLessEqual(len(cell(r, i, i-d)), 3)
                self.assertEqual(adjacent(r, i), i-3+i % 2)
            for x in (22, 400, 10**60):
                finish(r, x)
        with self.assertRaises(AssertionError):
            band(0, 10, 4)
        with self.assertRaises(AssertionError):
            band(1, 4, 9)
        with self.assertRaises(AssertionError):
            column(1, 8)

    def test_exceptional_rows(self):
        self.assertEqual([column(0, i) for i in range(3, 8)], [N, E, 1, E, E])
        self.assertEqual([column(1, i) for i in range(3, 8)], [N]*5)
        self.assertEqual(cell(0, 3, 5), [2, 1, O, N])
        self.assertEqual(cell(0, 3, 7), [2, E, O, N])
        self.assertEqual(cell(1, 8, 3), [7, 6, 5, 4, 3, 2, N])
        self.assertEqual(cell(0, 8, 3), [7, 6, N])
        self.assertNotEqual(band(1, 3, 4), band(0, 3, 4))

    def test_high_ordinary(self):
        for d in range(50, 90):
            self.assertEqual(product(d, d-2, 10), d-3)
            for k in (0, 1):
                e = 30 + k
                next_height = product(d, e, 10)
                if d % 2 == k:
                    self.assertEqual(next_height, e-1)
                    self.assertEqual(product(d, next_height, 10), 0)
                else:
                    self.assertEqual(next_height, 0)

    def test_stack_inequalities(self):
        for n in range(10, 40, 6):
            w = n**(n+1)
            for a in (w, n*w, n*n*w):
                for b in (w, n*w, n*n*w):
                    for e in range(5):
                        for s in (n*a, n*n*a, n**3*a):
                            h = s-a-1-(b-e)
                            self.assertTrue(h <= 0 or h > 50)
                    z = n*max(a, b)
                    self.assertGreater(z-z//n-1-(2*a+b), 50)
