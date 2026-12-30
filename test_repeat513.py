"""Independent finite reductions for the two clocks of report 513."""
import unittest

import blc
from ait_replay import output
from atlas import numeral
from blocks_bound import named
from fold499 import U
from frames502 import join
from ranges import program
from repeat513 import cycle, prove
from shortlist35 import nf
from symbolic import I


class Repeat(unittest.TestCase):
    def test_replication(self):
        for d in (1, 2, 3):
            # Two payloads, one dependent on a later binder.
            k = d
            for _ in range(d):
                k = (k,)
            b = (join(1, (0, k, I)),)
            b = (b,)
            for p in (1, 2, 3):
                x = numeral(2)
                kx = x
                for _ in range(d):
                    kx = (kx,)
                # Use a rigid head so that the replicated word stays visible.
                z = 0
                t = (((numeral(p), b), z), x)
                self.assertEqual(nf(t), join(z, (x, *((kx, I)*p))))

    def test_periods(self):
        b = named(r"\b\c.b c (\d.c)")
        self.assertEqual(len(cycle((b,b), ((b,),))[0]), 3)
        self.assertEqual(len(cycle(b, (b,))[0]), 4)
        self.assertIsNone(prove(U))
        with self.assertRaises(ValueError):
            prove(0)
        # Dependence on the first binder would invalidate replication.
        self.assertIsNone(prove(named(r"\m.m (m (\a.a (\b\c.b c b)) m)")))

    def test_originals(self):
        for size, rank, word, early in (
                (38,22418547,"m",set()),
                (41,142676070,"m",{1}),
                (41,210240226,"mmnmmmmmmnmm",{0,1,3}),
                (41,211731064,"mmnnmm",{3})):
            b = blc.parse(program(size, rank))
            self.assertEqual(prove(b), "period-" + word)
            for n in range(50):
                hit = n in early if n < 6 else word[n % len(word)] == "n"
                try:
                    score = output(b, n, limit=500000)
                except ValueError:
                    score = None
                if hit:
                    self.assertEqual(score, n, (rank, n))
                else:
                    self.assertIn(score, ("I", None), (rank, n))
