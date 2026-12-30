from functools import cache
from unittest import TestCase

from atlas import numeral
from blocks_bound import named
from demand608 import CASES, family, prove, swap_return
from shortlist35 import nf, literal


class Demands(TestCase):
    def test_syntax(self):
        for text, expected in (
            (r"m (m (\a.a (\b\c.a c b))) (m m)", "flip"),
            (r"m ((m m) (\a.a (a (\b\c.a c b))) m)", "double-flip"),
            (r"m (m (\a.a a (\b\c.a c b))) (m m) m", "square-flip"),
            (r"m (m D) (\a\b.b m (a b))", "square-13772494"),
            (r"m (m (\a\b.b a D)) (m m) I", "identity"),
            (r"m (\a.a a (\b\c.c b a)) m", None),
            (r"m (\a.a a (\b\c.a c b)) (\a.m)", None),
            (r"m (\a\b.b a D) m (\a.m)", None),
            (r"m D (\a\b.b (a m) b)", None),
        ):
            self.assertEqual(family(named(r"\m."+text)), expected)
        self.assertEqual(sum(bool(family(t)) for t in CASES), 10)
        self.assertTrue(all(prove(t) for t in CASES))

    def test_gap(self):
        for n in range(2, 11):
            for p in range(2, 25):
                for k in (0, 1, 21, 100):
                    i, j = p-1, k+n*(p-1)
                    while i > 1:
                        i, j = i-1, j-1
                    i, j = j, j-1+n*p
                    while i != 1:
                        i, j = j, i-1
                    self.assertEqual(j-1, swap_return(n, p, k))

    def test_parities(self):
        # Even and odd sample repetition counts. Replay the Y rules from
        # 13772648 using a period check at each power.
        for s in (4, 5):
            @cache
            def act(a, b):
                i, r = a
                if i == 0:
                    return b[0], s
                if r > 1:
                    y = b
                    for _ in range(r):
                        y = act((i, 1), y)
                    self.assertEqual(act((i, 1), act((i, 1), y)), y)
                    return y
                return act(act(b, act(b, (0, s))), (i-1, 1))

            for j in range(1, 60):
                y = j, 1
                self.assertEqual(act(y, act(y, (0, s))), (0 if j%2 else j-1, s))
                if j%2:
                    self.assertEqual(act(y, (j-1, 1)), (0, s))
                    self.assertEqual(act((2, 1), y), (1, s))

    def test_small(self):
        for t, k in CASES.items():
            if k in (13248630, 13760995, 13761271):
                continue
            for n in (0, 1):
                hit = literal(nf((t, numeral(n))))
                positive = (13258205, 15245527, 15746927, 15746953, 15839225, 15839236)
                zero = (17240161, 17253333, 17285833)
                self.assertEqual(hit, n if k in (positive if n else zero) else None)
        for t, k in CASES.items():
            if k in (15839236, 15839306):
                for n in range(2, 12):
                    self.assertEqual(literal(nf((t, numeral(n)))), n)
