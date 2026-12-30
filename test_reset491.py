import unittest

import blc
from ait_replay import output
from atlas import numeral
from blocks_bound import named
import reset491 as r
from shortlist35 import nf


class FastReset(unittest.TestCase):
    def test_archive(self):
        counts = r.audit()
        self.assertEqual(sum(sum(c.values()) for c in counts.values()), 412)

    def test_program(self):
        self.assertEqual(blc.encode(r.RESET), "00010101011000000001010110111011011110101010")
        self.assertEqual((output(r.RESET, 0), output(r.RESET, 1)), (0, 1))
        self.assertIsNone(r.lower(r.R[0]))
        self.assertIsNone(r.lower(r.RESET[0]))
        self.assertIsNone(r.lower(named(r"\m.m (\a\b\c.c a b (c c)) m m m")[0]))

    def test_readout(self):
        # Keep f rigid. H_m M f C_y applies f exactly n^y times to M.
        for n in range(2, 5):
            step = (r.RESET[0][0][0][0][1],), numeral(n)
            for y in range(n, 5):
                h = (((step, numeral(n)), 0), numeral(y))
                # Traverse the beta normal form directly under lambda f.
                w = nf((h,))[0]
                for _ in range(n ** y):
                    self.assertEqual(w[0], 0)
                    w = w[1]
                self.assertEqual(w, numeral(n))

    def test_rules(self):
        for body, result in [
            (r"m (\a\b\c.c a c c) m m m", "constant"),
            (r"m (\a\b.a (\c.b c c)) m m m", "precompose"),
            (r"m (\a\b\c.c a b c) m (\x.m) m", "stable-seed"),
            (r"m (m (\a\b\c.c a c c) m m) m", "constant"),
        ]:
            f = named(r"\m." + body)
            self.assertEqual(r.lower(f[0]), result)
