from unittest import TestCase

from boundary644b import SOURCE, check, third, verdict
from square635 import product


class MovingBoundary(TestCase):
    def test_domain(self):
        for n in range(120):
            self.assertEqual(verdict(SOURCE, n) != "unknown",
                             n % 6 == 3 or (n >= 10 and n % 6 == 2))
        self.assertEqual(verdict("00"+SOURCE, 14), "unknown")

    def test_orbits(self):
        for n in range(10, 106, 2):
            w = n**(n+1)
            if n % 3 != 2:
                for k in range(1, 25):
                    self.assertEqual(third(n, k) == "N", k % 2 == 0)
            else:
                check(n)
                self.assertEqual(third(n, 5*w), "unknown")
                with self.assertRaises(ValueError):
                    third(n, w, 4*w)

    def test_boundary(self):
        for n in range(14, 110, 6):
            w = n**(n+1)
            for i in (4*w+2, 6*w, w*w, 10*w*w):
                h = third(n, w, i)
                self.assertEqual(h, i+3-w)
                self.assertGreater(h, 2*w)
                self.assertEqual(third(n, i+2, i), 1)
                self.assertEqual(third(n, i+3, i), "N")
                self.assertGreater(2*h, i+3)
                self.assertEqual(third(n, 2*h, i), "Q2")

    def test_powered_parent_and_bare_action(self):
        for i in range(7, 81):
            for t in range(3, 42, 2):
                k = product(t, i-1, 10)
                if i % 2 == 0:
                    self.assertEqual(k, i-2)
                    self.assertEqual(product(t, k, 10), 0)
                else:
                    self.assertEqual(k, 0)
                    self.assertEqual(product(i, 2, 2*i), 0)
            self.assertEqual(product(i, i-2, 10), i-3)

    def test_single_stack(self):
        for n in (10, 14, 16, 20):
            w = n**(n+1)
            for b in (w, n*w, n**3*w):
                for m in (b, b-1):
                    for e in (5, m//2, m):
                        self.assertLessEqual(b-(e+1)-1-(m-e), 0)
                        self.assertGreaterEqual(n*b-b-1-(m-e), (n-2)*b-1)
