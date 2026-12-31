from unittest import TestCase

from atlas import numeral
from blocks_bound import named
from shortlist35 import nf
from strip621 import N, Block, cycle, matches, table


class Strip(TestCase):
    def test_guard(self):
        for t in (r"\m.m D (\a\b.b (b m a))",
                  r"\m.(m m) (m D) (\a\b.b (b (m m) a)) m"):
            self.assertTrue(matches(named(t)))
        for t in (r"\m.m D (\a\b.b (b a m))",
                  r"\m.m D (\a\b.b (b b a))",
                  r"\m.m D (\a\b.b m (b a))",
                  r"\m.D (\a\b.b (b m a))",
                  r"\m.m D (\a\b.b (b m a)) (\x\y.x)"):
            self.assertFalse(matches(named(t)))

    def test_power(self):
        for n in (2, 3):
            g = named(r"\m\a\b.b (b m a)"), numeral(n)
            for t in (2, 3):
                self.assertEqual(nf(((g, 0), numeral(t))),
                                 nf((numeral(t*n**t), 0)))

    def test_symbolic(self):
        for residue in (3, 9):
            self.assertEqual(cycle(residue), 18594)
            app, _ = table(residue)
            with self.assertRaises(AssertionError):
                app(Block(1), Block(8, False, 1, "j"))
            self.assertEqual(app(Block(1), Block(1, False, 9)), N)
            self.assertEqual(app(Block(1), Block(29, False, 1, "j")),
                             Block(1, False, 9))
            self.assertEqual(app(Block(1), Block(28, False, 1, "j")),
                             Block(27, False, 9, "j"))
