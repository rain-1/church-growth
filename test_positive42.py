import csv
from collections import Counter
from pathlib import Path
import unittest

from ait_replay import output
from atlas import numeral
import blc
from blocks_bound import named
import positive42 as pos
from symbolic import D, I
from tier35 import simplify


class Positive42(unittest.TestCase):
    def test_compressed(self):
        for body in (r"\a\b.a (n a b)", r"\a\b.n a (a b)"):
            f = named(r"\n.(\a.a (a (a a))) (" + body + ")")
            self.assertEqual(pos.prove(f), ("yes", "compressed-spine-1"))
        for tree in (r"a (\b.b (b a))", r"a (\b.b b a)", r"a (a (\b.b a))"):
            f = (named(r"\a." + tree), numeral(3))
            self.assertTrue(pos.compressed(f, 0, 1))
            self.assertEqual(pos.prove(f), ("yes", "compressed-spine-1"))
        # Identity as an answer is not C_1. Zero is not a positive clock.
        self.assertIsNone(pos.prove((I,)))
        self.assertIsNone(pos.prove(named(r"\n.n Z")))
        self.assertTrue(pos.compressed((numeral(1),), 0))

    def test_composition_words(self):
        for m in range(4):
            for k in range(1, 4):
                body = numeral(k)[0]
                for _ in range(m):
                    body = 1, body
                a = ((body,),)
                self.assertTrue(pos.composition_tree((a, (a, a))))
                self.assertEqual(output(a, 2), k * 2**m)
        self.assertFalse(pos.composition_tree(numeral(0)))
        self.assertFalse(pos.composition_tree(named(r"\g\x.g (\z.z)")))
        self.assertFalse(pos.composition_tree(D))

    def test_guarded_words(self):
        a = named(r"\g\x.g (\z.g x z)")
        for tree in (r"\a.a (a (a a))", r"\a.a a (a a)", r"\a.a a a a"):
            f = named(tree), a
            self.assertFalse(pos.composition_tree(f))
            self.assertEqual(pos.prove_tail(f), ("yes", "guarded-composition"))
        self.assertFalse(pos.composition_tree(named(r"\g\x.g (\z.g z z)"), eta=True))
        self.assertFalse(pos.composition_tree(named(r"\g\x.g (\z.g x x)"), eta=True))
        short = named(r"\n.(\b.b b b) (\b\c.b c (c n b))")
        self.assertEqual(pos.prove_tail(short), ("yes", "short-size-change-flow"))

    def test_forest(self):
        f = named(r"\n.n (n (n (\b\c.c (b c b)) n)) n")
        self.assertEqual(pos.prove(f), ("yes", "marked-forest"))
        for n in (2, 3):
            self.assertTrue(pos.numerical(pos.towers(f[0], n)))
        with self.assertRaises(pos.Outside):
            pos.towers(named(r"\n.n (\b\c.c c) n n")[0], 2)
        g = named(r"\n.(\x.x x x) (n (\b\c.c (c (\d.b))) n)")
        self.assertEqual(pos.prove(g), ("yes", "constant-diagonal"))

    def test_stack(self):
        examples = {
            "stack-parity": r"\n.n (n (n (\b.b (\c.b)))) (n K n)",
            "stack-identity": r"\n.n n (\b.b (n I)) (n n K)",
            "stack-maps": r"\n.n (\b\c.c (b c c)) (n K) n",
            "stack-one": r"\n.n (n (\b.b (b (n K) I))) n",
            "stack-two": r"\n.n (n (\b.n (b (b K) I))) n",
            "stack-recharge": r"\n.n (n (n (\b.b (n K I)))) n",
        }
        for rule, term in examples.items():
            f = named(term)
            self.assertEqual(pos.prove(f), ("yes", rule))
            for n in (0, 1, 2):
                self.assertIs(type(output(f, n, limit=100000)), int)
        self.assertFalse(pos.stack_maps(named(r"\n.n (\b\c.b c) (n K) n")[0]))
        self.assertFalse(pos.stack_orbits(named(r"\n.n (n (\b.b (n K I))) n")[0]))

    def test_flow(self):
        f = simplify(named(r"\n.(\b.b b b) (\b\c.c b (c b n))"))
        self.assertFalse(pos.word_bound.prove(f))
        for n, cells in [(2, 20), (3, 19)]:
            table = pos.Flow(n, 2, 2, 2, 2)
            self.assertEqual(table.solve(f), {("N", n % 2)})
            self.assertEqual(sum(k[0] == "app" for k in table.values), cells)
            self.assertTrue(pos.size_change(table))
        g = simplify(named(r"\n\z.(\c.c c I) (n (\c\d.c d I))"))
        self.assertTrue(pos.word_bound.prove(g))
        table = pos.Flow(2, 2, 2, 2, 2)
        self.assertEqual(table.solve(g), {("k", "I", 0)})
        self.assertFalse(pos.size_change(table))
        self.assertEqual(pos.prove(g), ("yes", "word-flow"))

    def test_size_change(self):
        # A two-step path is needed to expose this strict diagonal.
        swap = ((0, 2, 0), (1, 0, 0), (0, 0, 0))
        weak = ((0, 1, 0), (1, 0, 0), (0, 0, 0))
        self.assertTrue(pos.terminating({1: {(1, swap)}}))
        self.assertFalse(pos.terminating({1: {(1, weak)}}))
        self.assertFalse(pos.terminating({1: {(1, swap), (1, weak)}}))
        f = ((D, D),)
        table = pos.Flow(2, 2, 2, 2, 2)
        self.assertFalse(table.solve(f))
        self.assertFalse(pos.size_change(table))
        self.assertIsNone(pos.prove(f))

    def test_frontier(self):
        root = Path(__file__).parent / "results"
        with (root / "strict41-transfer.csv").open() as stream:
            old = {r["program"] for r in csv.DictReader(stream)}
        with (root / "race41.csv").open() as stream:
            fs = [blc.parse(r["program"]) for r in csv.DictReader(stream)
                  if r["bits"] == "42" and r["status"] in ("conditional", "open")
                  and r["program"] not in old]
        self.assertEqual(len(fs), 394)
        checked = Counter()
        for f in fs:
            answer = pos.prove(f) or pos.prove_tail(f)
            if answer is not None:
                self.assertEqual(answer[0], "yes")
                checked[answer[1]] += 1
        self.assertEqual(checked, {
            "compressed-spine-1": 32, "compressed-spine-2": 1,
            "composition-tree": 1, "marked-forest": 16,
            "constant-diagonal": 2, "stack-parity": 5, "stack-identity": 1,
            "stack-one": 2, "stack-two": 3, "stack-recharge": 1, "stack-maps": 5,
            "word-flow": 24, "size-change-flow": 45,
            "guarded-composition": 5, "short-size-change-flow": 6,
        })


if __name__ == "__main__":
    unittest.main()
