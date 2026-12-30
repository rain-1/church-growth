"""Finite controls for the compiler and triangular return theorem of note 515."""
import unittest

import blc
from atlas import numeral
from blocks_bound import named
from factory515 import prove
from fold499 import U as universal
from ranges import program
from shortlist35 import nf
from symbolic import D, I, K


def source(rank):
    return blc.parse(program(38, rank))


def wrap(count, term):
    for _ in range(count):
        term = (term,)
    return term


def projector(s):
    return (wrap(s, s),)


def step(s):
    return wrap(3, (((2, 2), 1), wrap(s, s)))


class Factories(unittest.TestCase):
    def test_triangular(self):
        for s in (1, 2, 3, 5):
            g = step(s)
            b = (((0, g), 0),)
            if s == 1:
                self.assertEqual(source(32067617), b)
            self.assertTrue(prove(b))
            self.assertIsNone(prove(b, recursive=False))
            self.assertEqual(nf((b, numeral(0))), numeral(0))
            for n in (1, 2):
                m = numeral(n)
                self.assertEqual(nf((g, (g, m))), projector(s))
            value = projector(s)
            time = 2
            for j in range(6):
                d = s*(j+1)
                self.assertEqual(time, 2+j+s*j*(j+1)//2)
                self.assertEqual(value, projector(d))
                for u in range(d, 1, -1):
                    value = nf((g, value))
                    self.assertEqual(value, wrap(u, projector(d)))
                    time += 1
                value = nf((g, value))
                self.assertEqual(value, wrap(1, projector(d+s)))
                value = nf((g, value))
                time += 2

    def test_manufactured(self):
        b = source(32112589)
        self.assertEqual(b, named(r"\m.m (\a.a (\b\c\d.b a c)) m"))
        self.assertTrue(prove(b))
        self.assertIsNone(prove(b, recursive=False))
        # F_a b c d = b a c.  Compile b -> E (R_a b) with E u = K o u.
        maker = named(r"\a\b\c\d.b a c")
        emit = named(r"\u\c.K (u c)")
        for a in (I, K, numeral(2)):
            for x in (I, numeral(2), (I,), ((K,),)):
                self.assertEqual(nf(((maker, a), x)), nf((emit, (x, a))))
        self.assertIsNone(prove(source(30030847), higher=False))
        self.assertTrue(prove(source(30030847)))

    def test_rightmost_reset(self):
        # z -> M(z(K(z I))) has two copies of z. Only the outer survives.
        template = named(r"\z\x.(\a\b.a (a b)) (z (K (z x)))")
        m = numeral(2)
        for t in (I, K, m):
            for d in range(1, 5):
                x = wrap(d, t)
                self.assertEqual(nf((template, x)), (nf((m, wrap(d-1, t))),))

    def test_refusals(self):
        with self.assertRaises(ValueError):
            prove(0)
        self.assertIsNone(prove(universal))
        self.assertIsNone(prove(source(32112589), budget=0))
        self.assertIsNone(prove((D, D)))
        # T x = x(K x). Extending the grammar to this letter is unsound.
        # (T o T) (K (T o T)) returns to itself.
        bad = named(r"(\a.a (K a)) (\b.(\x.x (K x)) ((\x.x (K x)) b))")
        self.assertIsNone(prove(bad))
