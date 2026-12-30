"""Independent tower suffixes, source identity and margins in report 478."""
import unittest

import blc
from blocks_bound import named
from reversal32 import J, depths, digits, formula, hit, record_input


def reduced_tower(n, h, m):
    """Second evaluation using a smaller modulus for each exponent.

    All moduli are 5-smooth. Keep small exponents exact to cover nonunits.
    """
    if m == 1:
        return 0
    if h == 1:
        return n % m
    phi = m
    for p in (2, 5):
        if m % p == 0:
            phi = phi // p * (p - 1)
    # Exact if the exponent is below phi, otherwise use phi plus the residue.
    small = 1
    for _ in range(h - 1):
        if small >= phi.bit_length():
            break
        small = n ** small
    else:
        if small < phi:
            return pow(n, small, m)
    return pow(n, phi + reduced_tower(n, h-1, phi), m)


class ReversalTests(unittest.TestCase):
    def test_program(self):
        self.assertEqual(blc.parse(J), named(r"\m.m (\a.a (\b\c.c b) m) m"))
        self.assertEqual([i for i in range(25) if hit(i)], [0, 3, 6, 12, 18, 24])
        self.assertEqual(formula(6), "T_6^[2](6)")
        self.assertEqual(formula(12), "T_12^[4](12)")
        for n in range(50):
            self.assertEqual(record_input(n), max(k for k in range(n+1) if hit(k)))
        self.assertEqual(depths(6), {"A": 2, "Delta": 1})
        self.assertEqual(depths(11), {"A": 1, "Delta": 1})
        self.assertEqual(depths(12), {"A": 4, "Delta": 3})

    def test_digits(self):
        for d in (1, 2, 3, 6, 17, 40, 80):
            for n in (3, 6, 12, 18, 24, 30, 60, 66, 120, 600):
                h = 28 if n == 3 else 4*d + 10
                self.assertEqual(digits(n, d), str(reduced_tower(n, h, 10**d)).zfill(d))
        self.assertEqual(digits(0, 2), "00")
        self.assertIsNone(digits(8))
        self.assertEqual(digits(6, 20), "67965593227447238656")
        self.assertEqual(digits(12, 20), "84931714421454012416")
        for args in ((6, 0), (-1, 8), (6, 15551)):
            with self.assertRaises(ValueError):
                digits(*args)
        with self.assertRaises(ValueError):
            depths(5)

    def test_round_budgets(self):
        for n in range(6, 500, 6):
            a = n//3
            self.assertLess(a + 1, n + 1)
            self.assertGreater(n**n//12, n)
            self.assertGreaterEqual(n//2 - 1, 2*(n//12))
            self.assertGreaterEqual(n//3 - 1, 2*(n//12))
            self.assertLess(3 + n//3, n)
            self.assertLess(n//2 + 1, n)


if __name__ == "__main__":
    unittest.main()
