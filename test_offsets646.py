import unittest

from offsets646 import (abstract_products, certified_levels, check_samples, check_tables,
                        possible_losses, pure, sample)


class Offsets(unittest.TestCase):
    def test_cells(self):
        self.assertEqual(check_tables(), (338000, 36400))

    def test_spacing(self):
        self.assertEqual(check_samples(), 960960)

    def test_moving_boundary(self):
        n = 11
        a, b = n**3, n**5
        self.assertIsNone(sample(n, a, [a]))
        self.assertEqual(sample(n, a, [a, b]), (a+b+10)//2-2*a)
        self.assertEqual(sample(n, n, [a]), (a+5)//2-2*n)
        for count, heights in [(1, [a]), (n+1, [a]), (a, [a, a]), (n, [n])]:
            with self.assertRaises(ValueError):
                sample(n, count, heights)

    def test_equal_or_shifted_bottom(self):
        for g, gp in ((83, 83), (83, 201), (201, 83)):
            cell = abstract_products(9, g, gp)
            self.assertEqual(cell(1, 0, 1, 0, True), 0)
            self.assertEqual(cell(1, 9, 1, 0), -9)
            self.assertEqual(cell(1, 10, 1, 0, True), 0)
        with self.assertRaises(ValueError):
            abstract_products(9, 83, 93)

    def test_only_two_interior_offsets(self):
        b = 11**25
        for d in (b, -b-1):
            l = 3*b
            self.assertEqual(pure(l+d, l, b), l-1)
            for delta in (-1, 1):
                self.assertEqual(pure(l+d+delta, l, b), 0)
        self.assertEqual(pure(b+1, 1, b), 1)
        self.assertEqual(pure(b+1, 1, b, first_budget=b+4), 0)
        with self.assertRaises(ValueError):
            pure(b+1, 1, b, first_budget=b+2)

    def test_boundary_in_the_descent(self):
        self.assertEqual(certified_levels(101), 54)
        self.assertEqual(possible_losses(101, 50), [])
        self.assertEqual(possible_losses(101, 51), [(49, 49)])
        for n in (9, 12):
            with self.assertRaises(ValueError):
                certified_levels(n)
