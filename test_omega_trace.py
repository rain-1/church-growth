from itertools import product
import unittest

import blc
from ait_replay import output
import omega_trace as walk


def direct(n):
    """Peel the least occupied power, without ranks or weights."""
    row = [0] * (n - 1) + [1]
    while True:
        yield tuple(row)
        if row == [0]:
            return
        i = next(i for i, c in enumerate(row) if c)
        row[i] -= 1
        if i:
            row[i - 1] = n
        if len(row) > 1 and not row[-1]:
            row.pop()


class Trace(unittest.TestCase):
    def test_seek(self):
        for n in range(2, 7):
            rows = list(direct(n))
            self.assertEqual(len(rows), len(set(rows)))
            self.assertEqual(len(rows) - 1, walk.count(n))
            self.assertEqual(sum(row[0] > 0 for row in rows), n**(n - 1))
            for i, row in enumerate(rows):
                self.assertEqual(walk.position(n, row), i)
                self.assertEqual(walk.at_step(n, i), row)

    def test_membership(self):
        for n in range(2, 6):
            proper = set(list(direct(n))[1:])
            for row in product(range(n + 2), repeat=n - 1):
                self.assertEqual(walk.first_input(row) <= n,
                                 walk.coefficients(row) in proper)
        self.assertEqual(walk.first_input((5, 3, 2)), 5)
        self.assertEqual(walk.position(5, (5, 3, 2)), 696)
        self.assertEqual(walk.position(6, (5, 3, 2)), 9219)
        self.assertIsNone(walk.position(5, (1, 5)))
        self.assertEqual(walk.position(5, (0, 5, 0)), walk.count(5) - 30)
        self.assertEqual(walk.at_step(100, walk.position(100, (5, 3, 2))), (5, 3, 2))

    def test_invalid(self):
        for row in [(), (2, -1), (False,)]:
            with self.assertRaises(ValueError):
                walk.first_input(row)
        for n, step in [(1, 0), (3, -1), (3, 14)]:
            with self.assertRaises(ValueError):
                walk.at_step(n, step)

    def test_thresholds(self):
        for row, expected in [
            ((0, 1), [(29, 29), (29, 29), (33, 33)]),
            ((1, 1, 0), [(33, 33), (33, 33), (37, 37)]),
            ((500, 1), [(33, 33), (33, 34), (39, 39)]),
            ((0, 2), [(33, 33), (34, 34), (41, 41)]),
            ((1, 2), [(33, 33), (36, 39), (41, 41)]),
            ((0, 4), [(33, 33), (36, 39), (41, 41)]),
            ((1, 4), [(33, 33), (36, 41), (41, 41)]),
            ((500, 500), [(33, 33), (36, 41), (41, 41)]),
            ((0, 0, 1), [(33, 33), (36, 41), (41, 41)]),
            ((0, 1, 1), [(33, 33), (36, 41), (41, 41)]),
            ((1, 1, 1), [(35, 37), (36, 41), (41, 41)]),
            ((0, 2, 1), [(35, 41), (36, 41), (41, 41)]),
            ((0, 0, 0, 1), [(35, 41), (36, 41), (41, 41)]),
        ]:
            self.assertEqual(list(walk.budgets(row).values()), expected)
        with self.assertRaises(ValueError):
            walk.budgets((3,))

    def test_reference(self):
        for row in product(range(3), repeat=3):
            t = walk.program(row)
            bits = blc.encode(t)
            self.assertEqual(blc.parse(bits), t)
            self.assertEqual(len(bits), 24 + sum((17 + 25*j)*c for j, c in enumerate(row)))
            self.assertEqual(output(t, 0), int(not row[0]))
            self.assertEqual(output(t, 1), 2)
        for row, n, expected in [((0,), 5, 6), ((1,), 4, 8), ((2,), 4, 64),
                                 ((3,), 2, 2048), ((0, 1), 2, 8)]:
            self.assertEqual(output(walk.program(row), n), expected)
        t = walk.diagonal()
        self.assertEqual(len(blc.encode(t)), 76)
        self.assertEqual([output(t, n) for n in [0, 1]], [0, 2])


if __name__ == "__main__":
    unittest.main()
