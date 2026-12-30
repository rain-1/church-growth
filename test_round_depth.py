import unittest

import blc
import fixed34
import reset37 as r
import reversal32
import round_depth as d


class Rounds(unittest.TestCase):
    def test_scales(self):
        for bits, scale in [(reversal32.J, "Delta"), (d.B, "L"), (r.D, "T")]:
            result = d.classify(bits)
            self.assertEqual((result.scale, result.onset), (scale, 6))
            self.assertEqual(result.formulas(), ("n/3-1",)*3)
        self.assertEqual(d.classify(r.DELAY).shifts, (-2, -2, 0))
        self.assertEqual(d.classify(r.PROBE).shifts, (-1, 0, 0))
        self.assertEqual(d.classify(r.OUTER).shifts, (-1,)*3)
        self.assertEqual(d.classify(r.SEED).shifts, (0,)*3)
        self.assertEqual(d.classify(r.SQUARE).formulas(), ("n^(2)/3-1",)*3)
        self.assertEqual(d.classify(r.CLOCK).formulas(), ("n^(n)/3-1",)*3)

    def test_both_grammars(self):
        for step, scale in [(d.FIXED_STEP, "L"), (r.partial_reset.STEP, "T")]:
            for seed in (0, (0, 0), (0, (0, 0))):
                term = (((0, (0, step)), seed),)
                result = d.classify(blc.encode(term))
                self.assertEqual(result.scale, scale)
                self.assertEqual(result.clock, d.towers.mul(d.towers.N, d.towers.N))
                self.assertEqual(result.shifts, (-int(seed == 0),)*3)
                self.assertIsNone(result.onset)
            for term in [((step, 0),), (((0, step), (0,)),), ((((0, step), 0), 0),)]:
                if blc.encode(term) == r.PROBE:
                    continue
                self.assertIsNone(d.classify(blc.encode(term)))
        for f in (fixed34.EVEN, fixed34.APPEND, (0,)):
            self.assertIsNone(d.classify(blc.encode(f)))

    def test_returned_margin(self):
        for x in range(6, 301):
            self.assertLessEqual(2*(x+1), (2*x+5)-3)
            self.assertGreaterEqual(4*x, 2*x+5)
            j = 2+2*x
            self.assertEqual(j+3, 2*x+5)
            self.assertGreater(6 * 2**(j-2), x)
            self.assertGreaterEqual(8*x, 2*(x+5)+5)
            self.assertGreaterEqual(x * 2**(x-2), 2*(x+5)+5)
            if x >= 12:
                n = x - x%6
                t = x - (x-4)%6
                self.assertEqual((t-1)//3 - 1, n//3 + d.classify(r.DELAY).shifts[x%6//2])


if __name__ == "__main__":
    unittest.main()
