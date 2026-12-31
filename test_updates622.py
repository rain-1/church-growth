from unittest import TestCase

from atlas import numeral
from blocks_bound import named
from shortlist35 import nf
from updates622 import STEPS, method, near, source, swaps


class Updates(TestCase):
    def test_syntax(self):
        for step, k in STEPS.items():
            body = ((0, ((0, 0), step)), (0, 0))
            self.assertEqual(method((body,)), k)
            self.assertEqual(method(((body, 0),)), None if k == 17253353 else k)
            self.assertIsNone(method(source(k)[0]))
            self.assertIsNone(method((((0, step), named("I")),)))
        self.assertIsNone(method(named(r"\m.m (\a.a a (\b\c.c b a)) m")))
        self.assertIsNone(method(named(r"\m.m (\a.a (\b.b (\c.c b a))) m")))

    def test_updates(self):
        t = named(r"\x\b\c.c x b")
        a = named(r"\x\b.b (\c.c x b)")
        for n in (1, 2):
            m = numeral(n)
            for k, count, op in [(17240158, n*n, t), (17253330, n**n, t),
                                 (17238224, n, a)]:
                step = source(k)[0][0][1]
                self.assertEqual(nf((step, m)), nf((numeral(count), (op, m))))

    def test_open_steps(self):
        t = named(r"\x\b\c.c x b")
        a = named(r"\x\b.b (\c.c x b)")
        for n in (1, 2):
            m = numeral(n)
            v = (t, m), 0
            u = m, (a, m)
            self.assertEqual(nf(((a, m), v)), nf(((numeral(n**n), v), 0)))
            self.assertEqual(nf(((a, u), v)),
                             nf((((numeral(n*n), (a, m)), v), 0)))

    def test_history(self):
        d = named(r"\x\b.b (\c.b x)")
        for r in range(1, 4):
            # D_x ([D_y]_r) = D_y^[2r-1] x at free x,y.
            v = d, 1
            self.assertEqual(nf(((d, 0), (numeral(r), v))),
                             nf(((numeral(2*r-1), v), 0)))
            # ([D_y]_r) ([D_y]_r) = D_y^[3r-2] y.
            z = numeral(r), v
            self.assertEqual(nf((z, z)), nf(((numeral(3*r-2), v), 1)))
            if r <= 2:
                # D_Z Z acts on Z first, so expand its base twice.
                self.assertEqual(nf(((d, z), z)), nf(((numeral(4*r-3), v), 1)))

    def test_swaps(self):
        for i in range(1, 30):
            for j in range(1, 30):
                x, y = i, j
                for d in range(min(i, j)):
                    self.assertEqual(swaps(i, j, d), (x, y))
                    x, y = y-1, x-1
        self.assertEqual(near(8), (8, 6))
        self.assertEqual(near(9), (5, 3))
