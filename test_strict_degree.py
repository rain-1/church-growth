"""Finite checks for the two-clock strict champion and residual identities."""
import unittest

import blc
import ranges
import strict_degree as d
import tier35
from ait_replay import output
from atlas import numeral
from shortlist35 import literal, nf


class StrictDegree(unittest.TestCase):
    def test_compression(self):
        for size, rank in d.SOURCES.items():
            f = blc.parse(ranges.program(size, rank))
            self.assertEqual(tier35.simplify(f), d.RECORD)
            self.assertEqual((output(f, 0), output(f, 1)), (0, 1))
            self.assertEqual(d.simple(f, originals=True), 'moving row')
            self.assertIsNone(d.simple(f))

    def test_zero(self):
        for q in (0, (0, 0), ((0, 0), 0)):
            for left in (0, (0, 0), ((0, 0), 0)):
                f = ((((q, d.W), (left, d.W)), 0),)
                self.assertEqual(d.strict_diagonal(f), q != (0, 0) and left != (0, 0))
                self.assertEqual(d.strict_diagonal(f), literal(nf((f, numeral(0)))) == 0)
                self.assertEqual(output(f, 1), 1)
        self.assertIsNone(d.strict_diagonal((0,)))

    def test_clocks(self):
        self.assertEqual(d.diagonal(d.RECORD), (0, 0))
        pair = 0, 0
        self.assertEqual(d.diagonal(((((pair, d.W), (0, d.W)), 0),)), (pair, 0))
        self.assertIsNone(d.diagonal(((((pair, d.W), (d.W, 0)), 0),)))
        for n in range(2, 6):
            for v in range(2, 7):
                # λf x. C_v (C_n f) x, holding W rigid.
                action = ((numeral(v), (numeral(n), 1)), 0)
                self.assertEqual(output(((action,),)), n * v)
                # The outer iterations split into the first and n-1 more.
                action = ((numeral(n - 1), 1), (1, 0))
                self.assertEqual(output(((action,),)), n)

    def test_numerical_action(self):
        for t in (1, 2):
            for a in (2, 3):
                exponent = pow(a, t ** a)
                if exponent <= 16:
                    self.assertEqual(output(d.W, t, a), a ** exponent)

    def test_identities(self):
        for bits, rank, answers in [
            (39, 14246048, [2, 3, 4]),
            (39, 60865264, [0, 0, 0]),
            (40, 25336520, [0, 0, 0]),
            (40, 25336558, [0, 0, 0]),
            (40, 61719654, [8, 81, 1024]),
            (40, 61719678, [256]),
            (40, 119700868, [0, 0, 0]),
            (40, 121013015, [2]),
            (40, 122014522, [2, 3, 4]),
        ]:
            f = blc.parse(ranges.program(bits, rank))
            for n, result in enumerate(answers, 2):
                with self.subTest(bits=bits, rank=rank, n=n):
                    self.assertEqual(output(f, n), result)

    def test_constant_seed(self):
        # The complete 994 at three is already costly without sharing.
        # Check the step on K M, with one more argument, at multiple n.
        f = blc.parse(ranges.program(40, 121013015))
        step = tier35.simplify(f)[0][0][0][1]
        for n in range(2, 7):
            self.assertEqual(output((step, (numeral(n),)), n), n)
