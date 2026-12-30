from unittest import TestCase

from atlas import numeral
from blocks_bound import named
from copies610 import BODIES, delay, period, recognize, source
from shortlist35 import literal, nf


class Copies(TestCase):
    def test_syntax(self):
        for body, want in (
            (r"m (m (\a.a (\b\c.b a ((c c) c) c))) (m m) m", (610, "4-leaves")),
            (r"m (\a.a (\b\c.b a c)) m", None),
            (r"m (\a.a (\b\c.b a (c b))) m", None),
            (r"m (\a.a (\b\c.b m (c c))) m", None),
            (r"(m m) (\a.a (\b\c\d.a (b d))) m", None),
            (r"m (\a.a (\b\c\d.a (b d))) m m", None),
            (r"m (\a.a (\b\c\d.a (b d))) (m m)", (611, "padding-17237261")),
        ):
            self.assertEqual(recognize(named(r"\m."+body)), want)

    def test_small(self):
        for k in BODIES:
            self.assertEqual(literal(nf((source(k), numeral(0)))), 0)
            self.assertIsNone(literal(nf((source(k), numeral(1)))))

    def test_wrappers(self):
        # A(K^r M), r positive. Check the three actual rewrites under binders.
        m = numeral(2)
        a = (named(r"\a\b\c.b a (\d.b)"), m)
        wrapped = lambda k: (wrapped(k-1),) if k else m
        advance = lambda r: 3 if r == 1 else r-1
        for r in range(1, 5):
            self.assertEqual(nf((a, wrapped(r))), wrapped(advance(r)))
        for s in range(8, 151):
            r = 1
            for _ in range(s*s):
                r = advance(r)
            r += 1  # E_1 wraps the result, s-1 more A calls remain
            for _ in range(s-1):
                r = advance(r)
            self.assertEqual(2+r, period(17237826, s))
            self.assertEqual(s % (2+r) == 0, s % 15 in (0, 5))

    def test_delay(self):
        # Count wraps and raises separately through B M and A^[s] B.
        for s in range(8, 91):
            raises, depth = 0, 1
            for _ in range(s*s+s):
                depth = (depth+1) % 3
                raises += depth == 0
            if depth == 0:
                self.assertEqual(period(17238552, s), "loop")
                continue
            self.assertEqual(depth, 1)
            raises, depth = raises+1, 0
            for _ in range(s-1):
                depth = (depth+1) % 3
                raises += depth == 0
            self.assertEqual(2+depth, period(17238552, s))
            self.assertEqual(raises, delay(17238552, s))
            if s % 3 == 2:
                self.assertEqual(pow(s, s, 3), 2 if s % 2 else 1)
            q = s**s
            self.assertEqual(delay(17237316, s), 2+(q*q-1)+(q-4))

    def test_erasures(self):
        # Open equations for both kinds of T. No assumption on the erased term.
        for body in (r"\a\b.b a (a (\c.b))", r"\a\b.a (b a (\c.b))"):
            step = "("+body+")"
            self.assertEqual(nf(named(r"\x\y."+step+r" x (\c\d.y)")),
                             nf(named(r"\x\y.y" if "b.b" in body else r"\x\y.x y")))
        for step in (r"(\a\b.a (b a (\c.b)))", r"(\a\b.b a (a (\c.b)))"):
            for t in (2, 3):
                n = numeral(t)
                a = named(step), numeral(2)
                self.assertEqual(nf((a, n)), (n,))
                self.assertEqual(nf((a, (n,))), ((n,),))
