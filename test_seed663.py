import csv
import unittest

from atlas import numeral
from blc import parse
from normal_size import trees
from seed663 import classify, K, R
from test_feedback_ladder import normal


class SeedCases(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with open("results/size652/race32.csv") as f:
            cls.rows = {i: parse(r["program"]) for i, r in enumerate(
                (r for r in csv.DictReader(f) if len(r["program"]) == 30), 1)}

    def test_replay(self):
        for i in range(35, 59):
            expected = ('excluded' if i in (35, 36, 37, 44) else
                        'below-I' if i == 47 else
                        None if i in (52, 55, 56) else 'primitive')
            self.assertEqual(classify(self.rows[i]), expected, i)

    def test_new_instances_and_boundaries(self):
        q = (0, 0)
        t = ((0, (((3,),),)),)
        self.assertEqual(classify((((q, t), ((1, t),)),)), 'excluded')
        self.assertIsNone(classify((((q, t), ((0, t),)),)))
        for a in ((1, (1, 1)), ((1, 1), 1)):
            step = ((((0, a), 0),),)
            self.assertEqual(classify((((0, step), 0),)), 'below-I')
            self.assertIsNone(classify((((q, step), 0),)))
            bad = (((0, (a, 0)),),)
            self.assertEqual(classify((((q, bad), 0),)), 'excluded')
        step = (((((1, ((0, 0), 0)), K), 1),),)
        self.assertEqual(classify((((q, step), 0),)), 'primitive')

    def test_laws(self):
        for n in range(2, 5):
            m = numeral(n)
            self.assertEqual(normal((self.rows[38], m)), ((m,),))
            self.assertEqual(normal((self.rows[42], m)), (K,))
            bits = trees((self.rows[53], m)).bits
            d = sum(n**i for i in range(1, n+1))
            self.assertEqual(bits, 5*n+6+(n+2)*d)
            if n >= 3:
                u = R
                for _ in range(n):
                    u = (R, u)
                self.assertEqual(normal((self.rows[41], m)), normal(u))
        # Count on the full tree. Each closure may be shared in the evaluator.
        self.assertEqual(trees((self.rows[54], numeral(3))).bits,
                         76087271402133343644324660)
        # One step of the right-rank builder is small before the self-pair.
        for n in range(1, 5):
            step = self.rows[47][0][0][1]
            self.assertEqual(trees((step, numeral(n))).bits, 5*n**n + 16)


if __name__ == "__main__":
    unittest.main()
