"""Independent finite reductions for the transport argument in report 523."""
from itertools import product
import unittest

import blc
from ait_replay import output
from atlas import numeral
from blocks_bound import named
from fold499 import U
from force523 import CUTOFF, prove, repeat_row, route_body, routing, search
from last_loss import contract
from ranges import program
from shortlist35 import nf
from symbolic import D, I


def run_steps(x, n):
    for _ in range(n):
        x = contract(x)
    return x


class StackTransfer(unittest.TestCase):
    def test_return(self):
        a = named(r"\m\a.m (\b.b (a a)) m")
        w = (a, a)
        b = blc.parse(program(38, 34795798))
        self.assertEqual(b, (D, a))
        self.assertEqual(prove(b), "loop-loop")
        self.assertIsNone(prove(b, transfer=False))
        self.assertIsNone(prove(b, lift=False))
        self.assertIsNone(prove(b, prefix=0))
        for p in (numeral(0), numeral(1), numeral(2), I):
            pp = p, p
            self.assertEqual(run_steps((w, p), 6), ((pp, w), ((0, pp),)))
            r = ((0, p),)
            self.assertEqual(run_steps((r, r), 2), pp)

    def test_return_family(self):
        for direct in (True, False):
            def h(x):
                first = x if direct else numeral(1)
                return (((x, x), first), (x, numeral(1)))

            body = ((1, ((0, h(1)),)), 1)
            a = ((body,),)
            for p in (a, numeral(1), numeral(2)):
                self.assertEqual(run_steps(((a, a), p), 6),
                                 ((h(p), h(a)), ((0, h(p)),)))

    def test_routing(self):
        for r in range(1, 4):
            for row in product(range(r), repeat=r):
                c = route_body(row)
                self.assertEqual(routing(c), row)
                for n in (CUTOFF, CUTOFF + 1):
                    end = repeat_row(row, n % 2)
                    if end:
                        self.assertEqual(nf((numeral(n), (c,))), (route_body(end),))
        self.assertIsNone(repeat_row((1, 2, 0), 0))
        self.assertIsNone(routing(((1, 1),)))

    def test_two_parities(self):
        b = blc.parse(program(41, 138517920))
        self.assertEqual(prove(b), "bound-shape")
        self.assertIsNone(prove(b, routes=False))
        self.assertEqual(output(b, 0), "I")
        self.assertEqual(output(b, 2), 256)
        for n in (1, 3):
            with self.assertRaises(ValueError):
                output(b, n)

    def test_erased_loop(self):
        # The occurrence of D D is never demanded.
        b = (((1,), (D, D)),)
        self.assertEqual(prove(b), "bound-bound")
        self.assertEqual(output(b, 20), 20)
        with self.assertRaises(ValueError):
            prove(0)
        self.assertIsNone(prove(U))
        self.assertIsNone(prove(I, budget=0))

    def test_small(self):
        accepted = 0
        for bits in range(4, 21):
            for b in blc.generate("bits", bits):
                for n in (CUTOFF, CUTOFF + 1):
                    z = search(b, n % 2)
                    if z and z != "bound":
                        accepted += 1
                        try:
                            ans = output(b, n, limit=500)
                        except (TimeoutError, RecursionError, ValueError):
                            continue
                        if type(ans) == int:
                            self.assertEqual(ans, 0, (n, b, z))
        self.assertGreater(accepted, 50)
