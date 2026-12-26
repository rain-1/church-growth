import unittest

import blc
import polymorphic as poly
from ait_replay import output
from symbolic import D, I


class Families(unittest.TestCase):
    def test_examples(self):
        t = poly.program()
        self.assertEqual(blc.encode(t), "00010101011000000001010101101110111011010101010")
        self.assertEqual([output(t, n) for n in range(2)], [0, 1])
        self.assertEqual(poly.recognize(t).height_floor, (1, 0))
        self.assertFalse(poly.recognize(t).beats_matching_j)
        big = poly.program((0, 0))
        self.assertEqual(len(blc.encode(big)), 51)
        self.assertTrue(poly.recognize(big).beats_matching_j)
        self.assertIsNone(poly.recognize(t, limit=1))

    def test_trees(self):
        x1 = poly.H, 0
        xn = (0, poly.H), 0
        self.assertEqual(poly.height((poly.H, xn)), (1, 1))
        self.assertFalse(poly.member((poly.H, (0, x1))))
        self.assertTrue(poly.member(((xn, x1), (xn, 0))))
        self.assertIsNone(poly.height((xn, x1)))
        # X_1 on M and M gives the input numeral at zero and one.
        f = (((x1, 0), 0),)
        self.assertIsNotNone(poly.recognize(f))
        self.assertEqual(output(poly.H, 2, 1, 2), 2)  # sixteen C1 applications
        # A tree passing the theorem's positive test can fail at zero.
        self.assertTrue(poly.member((0, 0)))
        self.assertIsNone(poly.recognize(((((0, 0), 0), 0),)))
        for bad in [I, (D, D), (((0, I), 0),), (((I, 0), 0),)]:
            self.assertIsNone(poly.recognize(bad))
