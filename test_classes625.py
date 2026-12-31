from unittest import TestCase

from atlas import numeral
from blocks_bound import named
from classes625 import classify
from shortlist35 import nf


class Classes(TestCase):
    def test_examples(self):
        for body in (r"\a\b.b (a a)", r"\a\b.a (b a)", r"\a\b.b a a",
                     r"\a\b.a b a", r"\a\b.b m a", r"\a\b.b (b m a)"):
            self.assertEqual(classify(named(r"\m.m (\x.x m ("+body+")) m")), "constructor")
        self.assertEqual(classify(named(r"\m.m D D")), None)
        self.assertEqual(classify(named(r"\m.m (D (\a\b.b (b m a))) m")), "self")

    def test_negative(self):
        # Do not freeze a captured state, or multiply two arbitrary suspensions.
        for term in (r"\m.m (\x.x m (\a\b.b x a)) m",
                     r"\m.m (\x.x (\a\b.b a a)) m",
                     r"\m.m (\x.x m (\a\b.b b)) m",
                     r"\m.m (\x.x m (\a\b.a b b)) m",
                     r"\m.m (\x.m x m) (\a\b.b a)",
                     r"\m.m (D (\a\b.b m (b a))) m"):
            self.assertIsNone(classify(named(term)), term)

    def test_reversal(self):
        r = named(r"\a\b.b a")
        h = named(r"\a\b\c\d.d c")
        for n in (2, 3):
            m = numeral(n)
            def step(x):
                return m, (x, m)
            self.assertEqual(nf(step(step(h))), nf((m, r)))
            def other(x):
                return (m, x), m
            self.assertEqual(nf(other(other(h))), nf(r))

    def test_map(self):
        h = named(r"\a\b.b (a b)")
        for n in (2, 3, 5):
            m = numeral(n)
            self.assertEqual(nf((((m, h), m), 0)), nf(((m, 0), (m, 0))))
