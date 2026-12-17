import csv
from collections import Counter
import unittest

import atlas
import blc
import closure
import domains
import positive
import replay27
import study


class Closure(unittest.TestCase):
    def test_ledger(self):
        rows = list(replay27.rows())
        self.assertEqual(len({r[0] for r in rows}), 52)
        self.assertEqual(Counter(r[1] for r in rows), dict(total=44, mixed=4, nowhere=4))
        with open("results/proofs27.csv") as src:
            self.assertEqual(list(csv.reader(src))[1:], [list(map(str, r)) for r in rows])

    def test_affine(self):
        # Copies of the old value are allowed. Duplicating a new binder
        # can produce the two divergent forks from note 10.
        step = ((((1, 1), (1, 0)),),)
        self.assertEqual(closure.variable_seed(step), "affine-unroll")
        for bits in ("00011000000101101001110110", "00011000000101110110011010"):
            self.assertIsNone(closure.prove(blc.parse(bits)))

    def test_algebra(self):
        self.assertTrue(closure.algebra((1, (0, 0))))
        self.assertFalse(closure.algebra((1, 1)))
        self.assertFalse(closure.algebra(((0, 0),)))
        self.assertFalse(closure.value(atlas.OMEGA))
        self.assertIsNone(positive.search((atlas.OMEGA,)))

    def test_cycle(self):
        self.assertFalse(closure.at_least_two(atlas.numeral(1)))
        self.assertTrue(closure.at_least_two(atlas.numeral(2)))
        for m in [0, (0, 0), (atlas.numeral(1), 0)]:
            f = ((atlas.DUP, (m, closure.TEST)),)
            self.assertEqual(domains.cutoff(f), (2, "test-cycle"))
        f = ((atlas.DUP, (atlas.numeral(1), closure.TEST)),)
        self.assertIsNone(closure.cutoff(f))

    def test_square(self):
        f = blc.parse("000001011100001011010110110")
        for i in range(5):
            self.assertEqual(atlas.point(f, i, 100000), study.square_neutral_score(i))
