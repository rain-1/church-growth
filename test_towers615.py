from unittest import TestCase

from atlas import numeral
from blocks_bound import named
from shortlist35 import nf
from towers615 import SOURCES, classify, prove, strip


class Towers(TestCase):
    def test_syntax(self):
        for k, kind in ((13762644, "triple"), (13774143, "squares")):
            self.assertEqual(classify(SOURCES[k]), kind)
        for text, expected in (
                (r"(\x.x x x) (m (m T))", "triple"),
                (r"(\x.x x x) ((m m) (m T))", None),
                (r"(\x.x x x) ((m m) T)", "triple"),
                (r"m D ((m m) (m T)) I", "squares"),
                (r"m D ((m m) ((m m) (m T)))", None),
                (r"D (D (m T)) m", "diagonal"),
                (r"D (m T)", None),
                (r"m D (m (\a\b.b a m))", None),
                (r"m D (m (\a\b.b (m m) a))", None)):
            t = named(r"\m."+text.replace("T", r"(\a\b.b m a)"))
            self.assertEqual(classify(t), expected)
            self.assertEqual(bool(prove(t)), bool(expected))

    def test_swap(self):
        for i in range(1, 25):
            for j in range(1, 25):
                x, y = i, j
                while min(x, y) > 1:
                    x, y = y-1, x-1
                self.assertEqual(strip(i, j), (x, y))

    def test_open_laws(self):
        # T x (T y) = y^[q] x and V_1 V_1 = V_w, under two free bases.
        for n in (1, 2):
            m = numeral(n)
            t = named(r"\m\a\b.b m a"), m
            self.assertEqual(nf(((t, 0), (t, 1))), nf(((numeral(n**n), 1), 0)))
            u = m, t
            b = t, u
            self.assertEqual(nf((b, b)), nf(((numeral(n*n**n), t), u)))
            self.assertEqual(nf(((u, u), u)), nf((SOURCES[13762644], m)))
