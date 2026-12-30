"""Finite controls for report 522. Divergence comes from checked returns."""
import unittest

import blc
from ait_replay import output
from atlas import numeral
from blocks_bound import named
from capture522 import TAIL, powers, prove, search
from fold499 import U
from ranges import program
from shortlist35 import nf
from symbolic import I, replace


def source(k):
    return blc.parse(program(38, k))


def family(d):
    return named(r"\m.D (m (\a.a (" + "\\b"*d + ".a m a)))")


def wrap(d, x):
    for _ in range(d):
        x = (x,)
    return x


class Capture(unittest.TestCase):
    def test_quartet(self):
        for k, body, labels in (
            (24667191, r"a (\b.a m a)", "2D-2N"),
            (24668049, r"a m (\b.m a)", "6DKN-6NDK"),
            (24668598, r"a (\b\c.m) (\b.a)", "6NKD-6DNK"),
            (24668623, r"m a I (\b.a)", "6DKK-6KDK"),
        ):
            b = source(k)
            self.assertEqual(b, named(r"\m.D (m (\a." + body + "))"))
            self.assertEqual(prove(b, fallback=False), labels)
            self.assertEqual(nf((b, numeral(0))), I)
        b = source(24667191)
        self.assertEqual(family(1), b)
        self.assertEqual(prove(b, baseline=True), "B0-A")
        self.assertEqual(nf((b, numeral(1))), numeral(1))
        self.assertEqual(nf((source(24668049), numeral(1))), numeral(1))
        self.assertEqual(nf((source(24668049), numeral(2))), wrap(2, numeral(4)))
        self.assertEqual(nf((source(24668623), numeral(1))), I)
        self.assertEqual(nf((source(24668623), numeral(2))), numeral(0))
        for n in (2, 3, 5, 6):
            expected = numeral(n) if n % 3 == 0 else (numeral(n),)
            self.assertEqual(nf((source(24668598), numeral(n))), expected)

    def test_wrapper_family(self):
        m = numeral(2)
        for d in range(1, 7):
            step = replace(family(d)[0][1][1], m)
            self.assertEqual(nf((step, m)), wrap(d, numeral(16)))
            for i in range(1, d + 2):
                self.assertEqual(nf((step, wrap(i, m))), wrap(i-1, m))
        # At n=2 and d=1 the call changes the exponent 2 to 32.
        step = replace(family(1)[0][1][1], m)
        q = m, step
        self.assertEqual(nf((q, m)), numeral(16))
        self.assertEqual(nf((numeral(16), (m, 0))), nf((numeral(32), 0)))
        self.assertEqual(prove(family(2)), "6DKK-6KDK")
        self.assertEqual(prove(family(3)), "4DK-4NK")
        self.assertIsNone(prove(family(3), moduli=(2,)))

    def test_clock(self):
        for m in (2, 4, 6, 8, 12, 18, 20, 24, 42, 60):
            table = powers(m)
            for i in range(TAIL, TAIL + 3*m):
                for b in range(m):
                    self.assertEqual(table[b][i % m], pow(b, i, m))
        with self.assertRaises(ValueError):
            powers(3)

    def test_demand(self):
        self.assertIsNone(prove(U))
        with self.assertRaises(ValueError):
            prove(0)
        self.assertIsNone(search(source(24667191), 0, budget=0))
        for p in (0, 1):
            self.assertEqual(search(named(r"\m.K m (D D)"), p), "N")
            self.assertEqual(search(named(r"\m.K (D D) m"), p), "D")
            self.assertEqual(search(named(r"\m.\x.D D"), p), "K")

    def test_small(self):
        checked = 0
        for size in range(4, 20):
            for b in blc.generate("bits", size):
                for n in (12, 13, 14):
                    tag = search(b, n % 6, 6)
                    if tag not in ("D", "N", "K", "S"):
                        continue
                    if tag == "D":
                        self.assertNotEqual(blc.run((b, numeral(n)), 200, 5000).status, "halt")
                    try:
                        ans = output(b, n, limit=500)
                    except (TimeoutError, RecursionError):
                        continue
                    except ValueError:
                        self.assertNotEqual(tag, "N")
                        continue
                    if tag == "N":
                        self.assertIs(type(ans), int)
                        self.assertGreaterEqual(ans, TAIL)
                        checked += 1
                    elif type(ans) == int:
                        self.assertEqual((tag, ans), ("K", 0))
        self.assertGreater(checked, 10)
