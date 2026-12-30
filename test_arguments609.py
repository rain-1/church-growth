from unittest import TestCase

from atlas import numeral
from arguments609 import LOW, MID, even_cycle, marked, prove, source
from blocks_bound import named
from shortlist35 import nf, literal


class Arguments(TestCase):
    def test_marks(self):
        for s in (r"\a\b.b (a b) a", r"\a\b.a (a b)"):
            self.assertTrue(marked(named(s)))
        for s in (r"\a\b.b (b b)", r"\a\b.a b b", r"\a\b.b"):
            self.assertFalse(marked(named(s)))

    def test_families(self):
        for s, answer in [
                (r"\m.m (m (\a\b.b (a b) a)) (\a.m m) (m m)", LOW),
                (r"\m.m (m (\a\b.b a b a)) (\a.m m) (m m)", LOW),
                (r"\m.m (\a\b.b a b a) m (m m)", None),
                (r"\m.m (\a\b.b a b a) (\a.m) I", None),
                (r"\m.m (\a\b.b (a b) a) m m", None),
                (r"\m.(\a.m m a a) (\a\b.a b a) m", MID),
                (r"\m.(\a.a a m) (m (m (\a\b.a b a)))", MID),
                (r"\m.(\a.a a m) (m (\a\b.a b b))", None),
                (r"\m.m (\a\b.a (\c.c b) a) (m m) (m m)", MID),
                (r"\m.m (\a\b.a (\c.c a) b b) (m m)", LOW)]:
            self.assertEqual(prove(named(s)), answer, s)

    def test_even(self):
        self.assertEqual(even_cycle(True), ([0, -1, -2],
                                            [(-1, -2), (1, -2), (-1, -2)]))
        self.assertEqual(even_cycle(False), ([0, -1, -2, "N", -4, -5],
                                             [(2, 3), (-2, 3), (2, 3)]))

    def test_small(self):
        for n in range(1, 4):
            self.assertEqual(literal(nf((source(17652539), numeral(n)))),
                             n if n % 2 == 0 else None)
            self.assertIn(literal(nf((source(17784524), numeral(n)))), (n, None))
            self.assertIn(literal(nf((source(17785373), numeral(n)))), (n, None))
        self.assertEqual(literal(nf((source(17783623), numeral(2)))), 16)
