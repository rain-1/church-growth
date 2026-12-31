from unittest import TestCase

from survivor641 import (budget, finite_y, loss_pairs, pure_orbit, short_probe,
                         tower_test, two_probes, w1)


class Survivor(TestCase):
    def test_strip(self):
        for n in range(3, 25, 2):
            cell = finite_y(n)
            for k in range(2, 100):
                self.assertEqual(cell(k, k-1), 0)
                self.assertEqual(cell(k, k+n), 0)
            self.assertEqual(cell(budget(n), 1), 0)
            with self.assertRaises(AssertionError):
                cell(budget(n)+1, 1)

    def test_orbit(self):
        for n in range(3, 12):
            for h in range(61):
                y = h
                for d in range(70):
                    self.assertEqual(pure_orbit(n, h, d), y)
                    if y is None:
                        # Representative only. Every new height is n*t².
                        y = w1(n, n**3)
                    else:
                        y = w1(n, y) if y else None
        self.assertEqual(pure_orbit(3, 3, 1), 1)
        self.assertEqual(pure_orbit(3, 3, 2), 0)
        self.assertEqual(pure_orbit(4, 10**80+1, 5*10**79), 1)

    def test_first_ladder(self):
        for n in range(3, 12):
            for p in range(n, 60, 2):
                for q in range(n, 50, 2):
                    self.assertIsNone(pure_orbit(n, 0, q+p-1))

    def test_final_copy(self):
        self.assertEqual(short_probe(7, 12, (5, 1)), 11)
        self.assertEqual(short_probe(7, 12, (6, 1)), 0)
        self.assertEqual(short_probe(7, 12, (7, 1)), 11)
        p = budget(7)
        self.assertEqual(short_probe(7, 12, (p-2, 1)), 11)
        self.assertEqual(short_probe(7, 12, (p-1, 1)), 0)
        self.assertIsNone(short_probe(7, 12, (p, 1)))
        self.assertIsNone(two_probes(7, (5, 1), None))
        self.assertEqual(two_probes(7, (5, 1), (6, 0)), 9)
        self.assertEqual(two_probes(7, (6, 1), None), "safe")
        with self.assertRaises(ValueError):
            two_probes(7, (1, 2), None)
        with self.assertRaises(ValueError):
            two_probes(3, (1, 0), None)

    def test_boundary(self):
        for n in range(5, 55, 2):
            for s in range(n):
                pairs = [(u, v) for u in range(s+1) for v in range(s+1)
                         if 2*n-5-2*(u+v) == 1]
                self.assertEqual(loss_pairs(n, s), pairs)
            b, s = budget(n), (n-3)//2
            self.assertEqual(loss_pairs(n, s, 4*b-5), [])
            self.assertEqual(loss_pairs(n, s, 4*b-3), [(s, s)])
            self.assertEqual(loss_pairs(n, s, n**3), [])

    def test_tower(self):
        for n in range(5, 24, 2):
            b = budget(n)
            self.assertEqual(tower_test(n, 0, 2*b+3), "safe")
            self.assertIsNone(tower_test(n, 0, 2*b+5))
            self.assertIsNone(tower_test(n, b, n**3))
            self.assertEqual(tower_test(n, b, n**3, 4), 2*n-5)
            with self.assertRaises(ValueError):
                tower_test(n, b, n**3, 3)
