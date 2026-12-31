from unittest import TestCase

from atlas import numeral
from blocks_bound import named
from negative42 import observe
from probes618 import H, SOURCE, STEP, diagonal, family, prove
from shortlist35 import literal, nf


class Probes(TestCase):
    def test_syntax(self):
        for t in (H, (H, (H, H)), ((H, H), H), (named(r"\x.x (x x) x"), H)):
            self.assertEqual(family(t), "composition")
        for t in ((H, named("I")), (named(r"\x.x I"), H),
                  named(r"\m.m (\a\b.a (b a) (\c.b)) (m m) m"),
                  named(r"\m.m (\a\b.b a a (\c.a)) m m")):
            self.assertIsNone(prove(t))
        self.assertEqual(family(named(r"\m.m (m (\a\b.b a a (\c.b))) (m m) m")),
                         "saturated")
        self.assertEqual(family(named(r"\m.(m m) (\a\b.a (b a) (\c.b)) (m m) (m m)")),
                         "diagonal")

    def test_lift(self):
        # T(u) v = [u,v], H H = H composed with the double lift.
        lift = named(r"\u\a\b.u (a b)")
        comp = named(r"\u\v\b.u (v b)")
        self.assertEqual(nf(((lift, 1), 0)), nf(((comp, 1), 0)))
        self.assertEqual(nf((H, H)), nf(((comp, H), (lift, (lift, H)))))

    def test_three(self):
        h = SOURCE[18890957][1]
        j = h, h
        self.assertEqual(nf((j, 0)), nf(((((0, 0), h), ((1, 1),)))))
        for n in range(1, 5):
            v = numeral(n)
            for x, y in (((v,), (((v,),),)), ((((v,),),), ((v,),)), (((v,),), (v,))):
                self.assertEqual(nf((h, x)), y)

    def test_rows(self):
        for n in (1, 2, 3):
            m = numeral(n)
            x = STEP[17784619], m
            self.assertEqual(nf((x, m)), (m,))
            self.assertEqual(nf((x, (((x,),),))), nf(x))
        self.assertEqual(literal(nf((SOURCE[17784602], numeral(2)))), 2)
        self.assertEqual(observe(SOURCE[17784602], 7, budget=150000), "shape")
        self.assertIsNone(diagonal(1, 6))

    def test_history(self):
        h = SOURCE[18891179][1]
        r = named(r"\x\y.y x")
        # H (H H) v = v (R^3 v) v (H H)
        j = h, h
        self.assertEqual(nf(((h, j), 0)), nf((((0, (r, (r, (r, 0)))), 0), j)))
        for s in (2, 3):
            m = numeral(s)
            x = h, (r, m)
            previous = [x]
            b = 0
            for _ in range(2, 6):
                x = h, x
                expected = b, m
                for _ in range(s-1):
                    expected = expected, b
                for earlier in previous:
                    expected = expected, earlier
                self.assertEqual(nf((x, 0)), nf(expected))
                previous.append(x)
                b = r, b

    def test_history_parity(self):
        # Directly check X_1 on M and on the singleton appender with M=C_2.
        m = numeral(2)
        r = named(r"\x\y.y x")
        a = r, m
        x = SOURCE[18891179][1], a
        self.assertEqual(nf((x, m)), nf((numeral(4), a)))
        # X_1 A reduces to A^[2] Z_1, a numeral after the first M.
        self.assertEqual(literal(nf((x, a))), 16)
        # Now re-evaluate the X_2 expansion using only the X_1 laws.
        # n = numerical, a = long appender, o/e = odd/even X_1 power.
        def x1(y):
            return "n" if y == "a" else "a"

        def product(x, y):
            if x == "n":
                return {"a": "a", "n": "n", "e": "e", "o": "e"}[y]
            if x == "a":
                return "n"  # at least two M operands
            return x1(y) if x == "o" else x1(x1(y))

        for s in range(8, 63, 6):
            for w, expected in zip("naeo", "enne"):
                v = product(w, "n")
                for _ in range(s-1):
                    v = product(v, w)
                self.assertEqual(product(v, "o"), expected)
