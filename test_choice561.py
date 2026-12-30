"""Regression tests for the basis producer and the short-source sieve."""
import csv
from pathlib import Path
import unittest

import blc
import sieve561 as s
import supply560 as g

lc = g.lc


class Basis(unittest.TestCase):
    def test_literal(self):
        bits = ("000000000101011111000000101011011011100111000000010001110000"
                "1111100110000010")
        self.assertEqual(len(bits), 76)
        self.assertEqual(blc.parse(bits), g.producer())
        self.assertTrue(g.safe(g.producer()))
        for n in range(3):
            self.assertEqual(g.safe(lc.church(n)), n < 2)

    def test_compile(self):
        code = g.compile_basis("AASKK")
        stack = []
        for digit in reversed(code):
            if digit == "A":
                stack.append((stack.pop(), stack.pop()))
            else:
                self.assertIn(digit, "02")
                stack.append((g.producer(), lc.church(int(digit))))
        self.assertEqual(len(stack), 1)
        self.assertEqual(lc.nf(stack[0]), lc.I)
        with self.assertRaises(ValueError):
            g.compile_basis("ASKK")


class Sieve(unittest.TestCase):
    def test_real_enumerators(self):
        for u in (blc.parse(g.BITS), g.enumerator()):
            self.assertFalse(s.misses_input(u))
            self.assertIsNone(s.append(u))
            self.assertFalse(s.restricted(u))
        # A rigid head with pending arguments must count as exposed.
        self.assertFalse(s.misses_input((lc.app(0, lc.I, lc.Z),)))
        self.assertTrue(s.misses_input(lc.K))
        self.assertTrue(s.misses_input(((lc.I, (0,)),)))

    def test_counterexamples(self):
        pair = lc.lam(3, lc.app(0, 2, 1))
        self.assertTrue(s.restricted(lc.church(5)))
        self.assertFalse(s.restricted(pair))
        self.assertTrue(s.affine(pair))
        self.assertFalse(s.affine(lc.church(5)))
        self.assertFalse(s.affine(lc.S))
        self.assertFalse(s.closed((1,)))
        self.assertFalse(s.restricted(0))

    def test_append(self):
        def loop(arg, seed):
            return (lc.app(0, ((0, arg),), seed),)
        self.assertEqual(s.append(loop(lc.K, 0)), "affine")
        self.assertEqual(s.append(loop(1, lc.I)), "restricted")
        self.assertIsNone(s.append(loop(0, lc.I)))
        self.assertIsNone(s.append(loop(lc.S, 0)))

    def test_archive(self):
        root = Path(__file__).parent / "results" / "choice561"
        with (root / "frontier.csv").open() as source:
            expected = [r for r in csv.DictReader(source) if s.classify(r) == "open"]
        with (root / "remaining.csv").open() as source:
            self.assertEqual(list(csv.DictReader(source)), expected)
        self.assertEqual(s.Counter(r["bits"] for r in expected), {"40": 131, "41": 370})


if __name__ == "__main__":
    unittest.main()
