"""Constructor identities, clock changes, negative controls for report 511."""
import unittest

import blc
from atlas import numeral
from blocks_bound import named
from clear511 import H, U, N, analyze, blocks, prove
from fixed34 import FIXED, state
from fold499 import U as universal
from frames502 import join
from ranges import program
from shortlist35 import nf
from symbolic import D, I


def source(k):
    return blc.parse(program(38, k))


def frame(*items):
    return (join(0, items),)


class Clearing(unittest.TestCase):
    def test_blocks(self):
        self.assertEqual(blocks([]), H)
        self.assertEqual(blocks([U, H, H, U, H]), U)
        for word in ([U], [U, U, H], [H, U], [None, H]):
            self.assertIsNone(blocks(word))
        self.assertEqual(analyze((U, H)), "pure")
        self.assertEqual(analyze((U, U)), "clear")
        self.assertIsNone(analyze(N, fuel=0))

    def test_templates(self):
        # Duplicating the parameter as a guarded payload is allowed.
        good = named(r"\m.m (\a.a (\b\c.c b m b m)) m")
        self.assertTrue(prove(good))
        self.assertTrue(prove(named(r"\m.m (\a.a (\b\c.c (\d.d b m) m)) m")))
        self.assertIsNone(analyze(D))
        self.assertTrue(prove(D))  # D M is a numeral even though D is no constructor.
        for t in ((D, D), universal, source(22418570),
                  named(r"\m.m (\a.a (\b\c.c b b m)) m")):
            self.assertIsNone(prove(t))
        with self.assertRaises(ValueError):
            prove(0)

    def test_powers(self):
        m = numeral(2)
        theta = ((((0, 1), m),),)
        for k in (1, 2, 3):
            c = numeral(k)
            self.assertEqual(nf((c, frame(m, I))), frame(*([m, I]*k)))
            self.assertEqual(nf((c, (m,))), (m,))
            for r in (1, 2, 3):
                self.assertEqual(nf((c, (numeral(r), theta))),
                                 nf((numeral(k*r), theta)))
                z = (numeral(r), theta)
                self.assertEqual(nf((frame(z, m), I)), nf((z, m)))

    def test_clocks(self):
        seed, square, power = map(source, (28874027, 32201996, 32451316))
        a = r"(\a.a (\b\c.c b m))"
        self.assertEqual(seed, named(r"\m.m " + a + " (m m)"))
        self.assertEqual(square, named(r"\m.m (m " + a + ") m"))
        self.assertEqual(power, named(r"\m.m m " + a + " m"))
        zero = numeral(0)
        for b, value in ((FIXED, zero), (seed, I), (square, zero), (power, I)):
            self.assertTrue(prove(b))
            self.assertEqual(nf((b, zero)), value)
            self.assertEqual(nf((b, numeral(1))), nf((FIXED, numeral(1))))
        for n in range(2, 101):
            for clock in (n, n*n, n**n):
                self.assertEqual(state(n, clock) == "numeral", n % 6 == 0)
        for cutoff in range(12, 1000):
            n = cutoff - cutoff % 6
            self.assertGreater(n*n//6, cutoff)
            self.assertGreater(n**n//6, cutoff*cutoff//3)
