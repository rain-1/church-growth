from unittest import TestCase

from blocks_bound import named
from fixed633 import K_CASE, R_CASE, SOURCE, check, find_level, products, prove


class Forced(TestCase):
    def test_check(self):
        check()

    def test_family(self):
        for case, grade in ((K_CASE, "below-L"), (R_CASE, "partial")):
            t = SOURCE[case]
            self.assertEqual(prove(t), grade)
            self.assertEqual(prove((((t, (0, 0)), 0),)), grade)
            self.assertIsNone(prove(((t, named("D")),)))
            self.assertIsNone(prove((t,)))

    def test_even(self):
        m, h, k, mul, _ = products(K_CASE, 0, 2)
        x = [m]
        for _ in range(25):
            x.append(h(x[-1]))
        for i in range(1, len(x)):
            self.assertEqual(mul(x[i], m), k(x[i-1]) if i % 2 else m)
            for j in range(len(x)):
                self.assertEqual(mul(x[i], k(x[j])),
                                 k(x[j-i if i <= j else i-1-j]))

    def test_no_guessing(self):
        with self.assertRaises(ValueError):
            find_level(1, limit=2)
