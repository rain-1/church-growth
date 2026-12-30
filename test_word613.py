from unittest import TestCase

from atlas import numeral
from blocks_bound import named
from last_loss import contract
from shortlist35 import nf, literal
from symbolic import D, replace
from word613 import SOURCE, padding, prove


def payload(t, p, q):
    if q > 1:
        arg = replace(t, None, 0, 1)
        t = 0
        for _ in range(q):
            t = arg, t
        t = (t,)
    t = replace(t, None, 0, p)
    for _ in range(p):
        t = (t,)
    return t


class Word(TestCase):
    def test_padding(self):
        for p in range(7):
            for q in range(1, 7):
                h = ((((1, 0), 1), payload(1, p, q)),),
                self.assertEqual(padding((D, h)), (p, q))
                # D H m -> H H m -> H m H (P H) -> m H m (P m) (P H).
                t = (D, h), 0
                for _ in range(5):
                    t = contract(t)
                self.assertEqual(t, ((((0, h), 0), payload(0, p, q)), payload(h, p, q)))

    def test_variants(self):
        for s in (r"\m.m (\a.a (\b\c.c (b a))) (m m)",
                  r"\m.m (m (\a.a a (\b\c.c (b a)))) m (m m)",
                  r"D (\x\b.x b x (\z\y.x (x (x y))))"):
            self.assertEqual(prove(named(s)), "below-L")
        for s in (r"D (\x\b.x b x (\z.b))",
                  r"D (\x\b.x b x (\z\y.x (x z)))",
                  r"\m.m (\a.a (\b\c.c b a)) m",
                  r"\m.m (\a.a (\b\c.c b m)) m",
                  r"\m.m (\a.a a (\b\c.c b a)) m"):
            self.assertIsNone(prove(named(s)))

    def test_small(self):
        for k, body in SOURCE.items():
            term = named(body)
            self.assertIsNone(literal(nf((term, numeral(1)))))
            self.assertEqual(literal(nf((term, numeral(0)))),
                             0 if k in (17237546, 17240111, 17253283) else None)
