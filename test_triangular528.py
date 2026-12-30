"""Small independent reductions for the triangular product, report 528."""
import unittest
import blc
from atlas import numeral
from blocks_bound import named
from fold499 import U
from ranges import program
from shortlist35 import nf
from symbolic import D, I
from triangular528 import PAIR, CHAIN, prove


def layer(step, i, a):
    z = (a,)
    for _ in range(i):
        z = nf((step, z))
    return z


class Triangle(unittest.TestCase):
    def test_table(self):
        for a, b in ((numeral(1), numeral(2)), (numeral(2), numeral(1))):
            for i in range(1, 5):
                x = layer(PAIR, i, a)
                self.assertEqual(nf((x, I)), a)
                self.assertEqual(nf((x, b)), a)
                self.assertEqual(nf((x, D)), nf((a, D)))
                for j in range(1, 5):
                    y = layer(PAIR, j, b)
                    self.assertEqual(nf((x, y)), a if i <= j else nf((b, y)))

    def test_sources(self):
        for rank, step, rule in (
            (24688147, CHAIN, "numeral"), (24688160, PAIR, "numeral"),
            (28383566, CHAIN, "numeral"), (28383631, PAIR, "square-power"),
        ):
            b = blc.parse(program(38, rank))
            base = ((0, step), (1,))
            self.assertEqual(b, (((D, base) if rank < 28000000 else (base, D)),))
            self.assertEqual(prove(b), rule + "-0")
            self.assertEqual(nf((b, numeral(0))), numeral(0))
            self.assertEqual(nf((b, numeral(1))),
                             numeral(1) if rule == "numeral" else D)
        m = numeral(2)
        r = layer(CHAIN, 2, m)
        self.assertEqual(nf((r, m)), numeral(16))
        self.assertEqual(nf((r, D)), numeral(256))

    def test_limits(self):
        self.assertIsNone(prove(U))
        with self.assertRaises(ValueError):
            prove(0)
        self.assertIsNone(prove(named(r"\m.D (m (\a\b.b a b) (\x.x))")))
