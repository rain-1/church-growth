"""Finite controls for the reversal identities of note 519."""
import unittest

import blc
from atlas import numeral
from blocks_bound import named
from fold499 import U
from maps519 import R, prove
from ranges import program
from shortlist35 import nf
from symbolic import D, I


def source(rank):
    return blc.parse(program(38, rank))


def repeat(f, p, a):
    for _ in range(p):
        a = nf((f, a))
    return a


class Reversals(unittest.TestCase):
    def test_wheels(self):
        self.assertEqual(R, named(r"\a\b.b a"))
        y = [repeat(R, i, R) for i in range(10)]
        m = numeral(2)
        for i in range(5):
            for j in range(5):
                k = i-j if i > j else j-i+1
                self.assertEqual(nf((y[i], y[j])), y[k])
            if i:
                self.assertEqual(nf((y[i], m)), nf((m, y[i-1])))
                for p in (2, 3, 4):
                    self.assertIn(repeat(y[i], p, m), y)
        for i in range(1, 5):
            v = repeat(R, i, m)
            self.assertEqual(nf((v, R)), v)

    def test_sources(self):
        b = source(24663930)
        self.assertEqual(b, named(r"\m.D (\a.a m (\b\c.c b) a)"))
        self.assertEqual(prove(b), "map0-0")
        self.assertEqual(nf((b, numeral(0))), nf((R, numeral(0))))
        self.assertIsNone(prove(b, wrap=False))
        for k, body in ((24668044, r"a m (\b\c.c b)"),
                        (24668870, r"a (\b\c.c b) m")):
            b = source(k)
            self.assertEqual(b, named(r"\m.D (m (\a." + body + "))"))
            self.assertIn("wheel", prove(b))
            self.assertIsNone(prove(b, wheel=False))

    def test_refusals(self):
        with self.assertRaises(ValueError):
            prove(0)
        self.assertIsNone(prove(U))
        self.assertIsNone(prove((D, D)))
        self.assertIsNone(prove(source(24663930), budget=0))

    def test_isolated_hit(self):
        # The three-stack computation stops just before expanding the tower.
        b = source(24668870)
        for n, i in ((2, 1), (4, 0), (5, 2), (6, 5), (7, 0), (8, 7)):
            m = numeral(n)
            self.assertEqual(nf((b, m)), nf((m, repeat(R, i, R))))
        self.assertEqual(nf((b, numeral(0))), I)
        self.assertEqual(nf((b, numeral(1))), nf((R, numeral(1))))
        m = numeral(3)
        t = (((0, R), m),)
        v = repeat(R, 2, m)
        start = repeat(t, 3, R)
        self.assertEqual(start, nf((m, R)))
        self.assertEqual(nf((t, (start, m))), nf((m, v)))
        self.assertEqual(nf((v, R)), v)
        self.assertEqual(nf((v, v)), numeral(27))
        spine = 0
        for _ in range(27):
            spine = spine, m
        self.assertEqual(nf((v, numeral(27))), (spine,))

    def test_long_orbits(self):
        # Literal multiplication of bare wheels, without the shortcut g.
        def left(i, j):
            return i - j if i > j else j - i + 1

        def apply(i, j, count):
            for _ in range(count):
                j = left(i, j)
            return j

        for n in range(9, 201):
            i = 0
            for _ in range(n - 1):
                i = apply(i, 0, n) - 1
            self.assertEqual(i, 4 if n % 2 else n - 1)
            j = apply(i, apply(i - 1, i - 1, n), n - 2)
            self.assertEqual(j, 3 if n % 2 else n - 3)
            i = j - 1
            for _ in range(n - 2):
                i = apply(i, 0, n) - 1
            self.assertEqual(i, 8 if n % 2 else n - 1)
