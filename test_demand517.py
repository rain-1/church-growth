"""Operational checks for report 517. Divergence comes from the proof."""
import unittest

import blc
from ait_replay import output
from atlas import numeral
from blocks_bound import named
from demand517 import prove, search
from fold499 import U
from last_loss import contract
from ranges import program
from shortlist35 import nf
from symbolic import replace


def source(rank):
    return blc.parse(program(38, rank))


def repeat(f, n, x):
    for _ in range(n):
        x = f, x
    return x


class Demand(unittest.TestCase):
    def test_return(self):
        step = named(r"\b.b (\c.b)")
        constructor = named(r"\m\a.a m (\b.b (\c.b)) a")
        b = source(24663932)
        self.assertEqual(b, named(r"\m.D (\a.a m (\b.b (\c.b)) a)"))
        self.assertEqual(search(b, 0), "cycle")
        self.assertEqual(search(b, 1), "shape")
        self.assertEqual(nf((b, numeral(0))), replace(constructor[0], numeral(0)))
        for n in range(1, 9):
            m = numeral(n)
            a = replace(constructor[0], m)
            self.assertEqual(nf((step, m)), (m,))
            self.assertEqual(nf((step, (m,))), m)
            self.assertEqual(nf((step, (a,))), a)
            t = step, a
            wanted = repeat(step, n, (a,))
            for _ in range(32):
                if t == wanted:
                    break
                t = contract(t)
            self.assertEqual(t, wanted)

    def test_delay(self):
        for rank in (24639935, 32114990):
            t = source(rank)
            self.assertIsNone(prove(t, depths=(0,)))
            self.assertEqual(prove(t), "cycle1")
        self.assertEqual(prove(source(24664761)), "cycle0")

    def test_wrong_goals(self):
        for expr in (r"\m.m", r"\m.K m (D D)", r"\m.(\g.K m (g g)) (\g.K m (g g))",
                     r"\m.m m"):
            self.assertIsNone(prove(named(expr)), expr)
        self.assertIsNone(prove(U))
        self.assertIsNone(search(source(24663932), budget=0))
        self.assertEqual(prove(named(r"\m.D D")), "cycle0")
        with self.assertRaises(ValueError):
            prove(0)

    def test_finite(self):
        checked = 0
        for size in range(4, 21):
            for b in blc.generate("bits", size):
                if prove(b):
                    for n in (10, 11):
                        try:
                            result = output(b, n, limit=500)
                        except (TimeoutError, RecursionError, ValueError):
                            continue
                        if type(result) is int:
                            self.assertLessEqual(result, 12)
                            checked += 1
        self.assertGreater(checked, 20)
