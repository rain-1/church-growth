from unittest import TestCase

from blocks_bound import named
from shortlist35 import nf
from square635 import countdown, product


class Return(TestCase):
    def test_unfold(self):
        # Substitute the known x M = C_r, leave M, U and a free.
        for r in (4, 6):
            def power(f, q, y):
                for _ in range(q):
                    y = f, y
                return y
            g = named(r"\m\a\b.b (b m a)")
            tower = (g, 2), 0
            # [U]_r under one binder, with U free at index 1 outside.
            waiting = (power(2, r, 0),)
            self.assertEqual(nf((tower, waiting)),
                             nf(power(1, r, (power(1, r, 2), 0))))

    def test_odd_after_even(self):
        for n in range(10, 52, 2):
            for q in range(4, 36, 2):
                for r in (n+q+2, n+q+6, 2*(n+q)):
                    jump = countdown(2, q, r)
                    self.assertEqual(jump % 2, 1)
                    self.assertGreaterEqual(countdown(jump, q, r+jump+1), n)
                    self.assertEqual(countdown(jump, q, r+jump+1), r-q-2)

    def test_parity(self):
        for i in range(8, 86, 2):
            for t in range(3, 73, 2):
                for k in (i-2, i-4):
                    self.assertGreaterEqual(k, 4)
                    self.assertEqual(product(t, k, 4), 0)
                self.assertEqual(product(i, t, 4), 0)
                for j in (i, t):
                    self.assertEqual(product(j, product(j, 0, 4), 4), 0)
        # At i=6 the lower outcome could require an actual count.
        self.assertNotEqual(product(11, 6-4, 4), 0)
