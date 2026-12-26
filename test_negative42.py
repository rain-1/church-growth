import csv
from pathlib import Path
import unittest

from atlas import numeral
import blc
from blocks_bound import named
from negative42 import Graph, Loop, atom, observe, prove, relay
from symbolic import D, I


class Negative42(unittest.TestCase):
    def test_graph(self):
        for n in range(10):
            self.assertEqual(observe(I, n), n)
        self.assertEqual(observe((I,), 0), "shape")
        self.assertEqual(observe((numeral(1),), 0), 1)
        self.assertEqual(observe((numeral(0),), 1), 0)
        self.assertEqual(observe(((D, D),), 1), "head-loop")
        self.assertEqual(observe(named(r"\n.\f.\x.(\a.a a) (\a.f (a a))"), 0),
                         "infinite-word")
        self.assertEqual(observe(named(r"\n.\f.\x.(\a.\b.a) x (D D)"), 0), 0)
        self.assertIsNone(observe(I, 1, budget=1))

    def test_rigid_variables_and_erasure(self):
        self.assertEqual(observe(named(r"\n.\f.\x.f f"), 0), "shape")
        self.assertEqual(observe(named(r"\n.\f.\x.x f"), 0), "shape")
        self.assertEqual(observe(named(r"\n.\f.\x.\z.x"), 0), "shape")
        self.assertEqual(observe(named(r"\n.\f.\x.f (f x)"), 0), 2)
        self.assertEqual(observe(named(r"\n.\f.\x.f ((\y.x) f)"), 0), 1)

    def test_demanded_cycle_before_first_lambda(self):
        f = named(r"D (\n.\a.n (\b.a (b a)) n a)")
        self.assertEqual([observe(f, n) for n in range(2)], [0, 1])
        self.assertIsNone(observe(f, 2, budget=100))
        g = Graph(1024)
        with self.assertRaises(Loop):
            g.head(g.build((f, numeral(2)), ()))

    def test_relay_family(self):
        for r in range(1, 5):
            for word in [(2, 1), (1, 2, 1), (2, 1, 1), (2, 2, 1, 2, 1)]:
                body = 0
                for i in reversed(word):
                    body = i, body
                a = ((body,),)
                for _ in range(r):
                    a = 0, a
                a = (a,)
                self.assertEqual(atom(a), ("A", r, word[::-1]))
                if r > 1:
                    self.assertTrue(relay((D, a)))
                    self.assertTrue(relay((a, a)))
                self.assertFalse(relay((a, a), n=0))
                self.assertFalse(relay((a, a), limit=0))

    def test_relay_boundary(self):
        a = named(r"\n.n (\a.\b.a (n (a b)))")
        self.assertFalse(relay((a, a)))
        self.assertFalse(relay((a, (a, a)), limit=1))
        self.assertTrue(relay((a, (a, a))))
        self.assertTrue(relay(((a, a), a)))
        self.assertIsNone(atom(named(r"\n.n (\a.\b.a (a b))")))
        self.assertIsNone(atom(named(r"\n.n (\a.\b.a (n b))")))
        # An eraser can discard a genuinely nonnormalizing operand.
        erased = ((I,), ((a, a), a))
        self.assertFalse(relay(erased))
        self.assertIsNone(prove(erased))

    def test_three_cycle(self):
        f = named(r"\n.D (n (\a.n (a I (\b.a)))) n")
        self.assertEqual(prove(f), ("no", "triple-return", 3))
        for n in (0, 1, 2, 4, 5):
            self.assertEqual(observe(f, n), n if n % 3 == 1 else 0)
        g = named(r"\n.D (n n (\a.n (a I (\b.a))))")
        self.assertEqual(prove(g), ("no", "triple-return", 3))
        h = named(r"\n.D ((\f.\x.f x) (\a.n (a I (\b.a)))) n")
        self.assertIsNone(prove(h))
        self.assertIsNone(prove(named(r"\n.D (n (\a.Z (a I (\b.a)))) n")))

    def test_even_swap(self):
        t = named(r"\n.\a.a n (n a) (\b.a) n")
        self.assertEqual(prove((D, t)), ("no", "even-swap", 2))
        self.assertEqual(prove((t, t)), ("no", "even-swap", 2))
        self.assertEqual([observe((D, t), n) for n in (0, 1, 3, 5)], [0, 1, 3, 5])
        u = named(r"\n.\a.a n (n a) (\b.a) (\c.n (n c))")
        self.assertEqual(prove((((D, u), (0, 0)),)), ("no", "even-swap", 2))
        self.assertIsNone(prove((((D, t), numeral(1)),)))
        v = named(r"\n.\a.a n (n a) (\b.a) I")
        from negative42 import swap
        self.assertFalse(swap(v))

    def test_strict_tail(self):
        t = named(r"\n.\a.n a (a (n (\b.n)) a)")
        self.assertEqual(prove((D, t)), ("no", "strict-tail", 2))
        self.assertEqual([observe((D, t), n) for n in (0, 1)], [0, 1])
        u = named(r"\n.\a.n a (a (a (n (\b.n))) a)")
        self.assertEqual(prove((u, u)), ("no", "strict-tail", 2))
        v = named(r"\n.\a.n a (a (a (n (\b.a))) a)")
        from negative42 import tail_square
        self.assertFalse(tail_square((D, v)))

    def test_frontier(self):
        expected = {
            388124404: ("triple-return", 3),
            414189337: ("strict-tail", 2),
            414317051: ("even-swap", 2),
            414360115: ("graph-head-loop", 2),
            414387485: ("graph-shape", 0),
            414410029: ("word-relay", 1),
            414410354: ("graph-shape", 0),
            414423586: ("graph-shape", 0),
            418589386: ("word-relay", 1),
            418589457: ("word-relay", 1),
            418836626: ("graph-shape", 0),
            418857196: ("word-relay", 1),
            418857267: ("word-relay", 1),
            421844379: ("graph-shape", 1),
        }
        got = {}
        with (Path(__file__).parent / "results/42/frontier.csv").open() as stream:
            for row in csv.DictReader(stream):
                f = blc.parse(row["program"])
                if v := prove(f):
                    self.assertEqual(v[0], "no")
                    got[int(row["rank"])] = v[1:]
                    if v[1] == "word-relay":
                        self.assertTrue(all(relay(f, n) for n in (1, 2, 3, 17)))
        self.assertEqual(got, expected)


if __name__ == "__main__":
    unittest.main()
