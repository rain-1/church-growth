from functools import cache
from unittest import TestCase
import blc
from atlas import numeral
from blocks_bound import named
from history605 import Machine, Collision, Limit, History, Level, odd_prefix
from returns602 import BODIES, reverse_table, rule
from shortlist35 import nf, literal


class Cycle(Exception):
    pass


def padded(n):
    """Note 603. Reduce only contractions needed on the way to H_n H_n."""
    W, Z, M = ("H", 0), ("Y", 0), ("M", 0)
    active = set()

    @cache
    def act(a, b):
        if (a, b) in active:
            raise Cycle
        active.add((a, b))
        kind, i = a
        if a == M:
            assert b[0] in "HY"
            result = Z if b == Z else ("power", b)
        elif a == Z:
            result = M
        elif a == W:
            assert b[0] in "HY"
            result = b[0], b[1]+1
        elif kind == "power":
            result = b
            for _ in range(n):
                result = act(i, result)
        else:
            assert i >= 1 and kind in "HY"
            result = act(act(b, Z), (kind, i-1))
        active.remove((a, b))
        return result

    h = act(W, W)
    h = act(h, h)
    assert h == ("H", n)
    return act(h, h)


class Returns(TestCase):
    def test_padded(self):
        for n in range(6, 40):
            if n % 2:
                with self.assertRaises(Cycle):
                    padded(n)
            else:
                self.assertEqual(padded(n), ("M", 0))

    def test_relations(self):
        self.assertEqual(reverse_table(0, 4)[1],
                         [((4, 2), (7, 1)), ((4, 1), (7, 1)), ((4, 2), (7, 1))])
        odd, loop = reverse_table(1, 50)
        self.assertIsNone(loop)
        for i, (d, r) in enumerate(odd):
            self.assertEqual(d, (0, 3))
            self.assertEqual(r, (2*i, 3))

    def test_small(self):
        for k in (8556117, 8557650, 9361640, 9680782, 8230710, 9394174):
            t = named(r"\m."+BODIES[k])
            z = nf((t, numeral(2)))
            self.assertEqual(literal(z), 16 if k == 9680782 else None)
        for k in (8557637, 8605027, 9680643):
            t = named(r"\m."+BODIES[k])
            self.assertEqual(len(blc.encode(t)), 36)
            self.assertEqual(literal(nf((t, numeral(1)))), 1 if k == 9680643 else None)

    def test_generalization(self):
        for body, result in [
            (r"m (m (\a.a (\b.b a b))) (m m) (\a.m)", 602),
            (r"m (m (\a\b.b (\c.c a) b)) m (m m)", 604),
            (r"D (m (m (\a\b.a b a))) (m m)", 605),
            (r"D (m (\a\b.b a a)) (m m)", None),
            (r"m (m (\a\b.b (\c.c a) b)) m I", None),
            (r"m (m (\a.a (\b.b a b))) (m m) (\a.a)", None),
        ]:
            self.assertEqual(rule(named(r"\m."+body)), result)

    def test_history(self):
        m = Machine(2)
        self.assertEqual(m.call(Level(2), 2), 16)
        self.assertEqual(m.call(2, Level(2, 2)), Level(2, 4))
        self.assertEqual(m.call(History(0), 2), Level(Level(2)))
        self.assertEqual(Machine(1).answer(1), Level(1))
        for i in range(1, 5):
            with self.assertRaises(Collision):
                m.call(History(i), History(2, 3))
        with self.assertRaises(Limit):
            Machine(4, fuel=2).answer(4)
        for n in range(7, 200, 2):
            self.assertEqual(odd_prefix(n), 0)
