from unittest import TestCase

import blc
from blocks_bound import named
from depth628 import CASES, Window, window
from ranges import program


class Depth(TestCase):
    def test_records(self):
        for (size, rank), result in CASES.items():
            self.assertEqual(window(blc.parse(program(size, rank))), result)

    def test_other_terms(self):
        self.assertIsNone(window(named(r"\m.m m (\a.a (\b\c.c b a)) m")))
        self.assertIsNone(window(named(r"\m.m (\a.a (\b\c.c (c a) b)) m")))
        self.assertEqual(window(named(r"\m.m ((m (m m)) (\a.a (\b\c.c (c b) a))) ((m m) m)")),
                         Window(2, ("u", "((u^u)^u)"), "(u^(u^u))"))

    def test_depth_arithmetic(self):
        for cutoff in range(12, 101):
            dates = [n for n in range(8, cutoff+1) if n%2 == 0]
            formulas = (lambda n: n, lambda n: n, lambda n: n*n, lambda n: n**n)
            for w, clock in zip(CASES.values(), formulas):
                latest = max(n for n in dates if clock(n)%4 == 0)
                self.assertEqual(latest, cutoff-cutoff%w.period)
                self.assertEqual(clock(latest)//4, max(clock(n)//4 for n in dates
                                                       if clock(n)%4 == 0))
                self.assertGreaterEqual(latest**2//4, cutoff+1)

    def test_all_trees_mod_four(self):
        # Exponents are even and positive on the even tail. Test all
        # possible indices mod 4 for the children of a composite tree.
        for n in range(8, 24, 2):
            for m in range(8, 24, 2):
                self.assertEqual(pow(n, m, 4), 0)
                self.assertEqual((n*m) % 4, 0)
