"""Tests for the ladder search and the diagonal transport schedule."""
from itertools import product
import unittest

from diagonal49 import D, Q, Schedule, Symbol, below, discover, grid, local
from ladder49 import O, candidates, canonical, infer, le, replay, source, synthesize


class LadderTests(unittest.TestCase):
    def test_source(self):
        source()

    def test_order(self):
        trees = list(candidates(4))
        for a, b in product(trees, repeat=2):
            self.assertEqual(le(a, b), below(a, b))
            self.assertEqual(le(a, b) and le(b, a), a == b)
            self.assertEqual(le((a,), (b,)), le(b, a))
            self.assertTrue(le(a, O))
            self.assertTrue(le(D, a))
            for c in trees:
                if le(a, b) and le(b, c):
                    self.assertTrue(le(a, c))

    def test_ladder(self):
        self.assertEqual(infer(24, 3), canonical())
        self.assertEqual(infer(24, 2), synthesize(24, 2, 4)[1])
        self.assertIsNone(infer(24, 4))
        for m in (4, 6, 8, 24):
            self.assertEqual(len(replay(m, canonical())), 2)
        with self.assertRaises(ValueError):
            replay(24, canonical(), cap=3)
        with self.assertRaises(ValueError):
            replay(4, canonical(), cap=33)
        with self.assertRaises(ValueError):
            replay(3, canonical())
        with self.assertRaises(ValueError):
            replay(24, canonical()[::2])

    def test_symbolic(self):
        local()
        self.assertTrue(below(D, Symbol("limit", 6)))
        self.assertFalse(below(D, Symbol("wide", 7)))
        self.assertFalse(below(Symbol("s", 2), Symbol("t", 2)))

    def test_discovery(self):
        self.assertEqual(list(discover(4)), [Schedule()])
        self.assertEqual(grid(16), 16)

    def test_negative_controls(self):
        with self.assertRaisesRegex(ValueError, "nonrepeatable"):
            grid(4, Schedule(corner=0))
        for k in (4, 8, 16):
            with self.assertRaisesRegex(ValueError, "nonrepeatable"):
                grid(k, extra=True)
        self.assertFalse(le(Q(Q(O)), Q(O)))


if __name__ == "__main__":
    unittest.main()
