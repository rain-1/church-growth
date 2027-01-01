import sys
import unittest

import blc
import positive
import short658 as s


class ShortProofs(unittest.TestCase):
    def test_three_bounds(self):
        for bits, k in (
            ("0000010111000011011000110", "fixed"),
            ("0001100000011110011110110", "elementary"),
            ("0001100000011110011101110", "towers"),
            ("000101100001101100110000110110", "towers"),
        ):
            self.assertEqual(s.classify(blc.parse(bits)), k)

    def test_memo_edges(self):
        t = blc.parse("000101100001101100110000110110")
        nodes, table, deps = s.replay(t, "lazy")
        done = set()
        for key in table:
            self.assertLessEqual(set(deps[key]), done)
            done.add(key)
        self.assertTrue(any(len(c) > len(set(c)) for c in deps.values()))
        self.assertEqual(s.detail(t, "lazy"), 2)
        self.assertTrue(nodes)

    def test_higher_order(self):
        for bits in ("00011000000110011101110", "00011000000111001111010",
                     "0001100000011100100111010"):
            self.assertIsNotNone(s.classify(blc.parse(bits)))

    def test_reject_feedback(self):
        # lambda m.m (lambda a.a delta a) m, independent dynamic clock.
        t = blc.parse("0001011000010110000110101010")
        self.assertTrue(positive.attempt(t, "lazy", 3000))
        self.assertEqual(s.detail(t, "lazy"), 3)
        self.assertIsNone(s.classify(t))
        self.assertIsNone(s.classify(blc.parse("0001011000011000011011010")))
        self.assertIsNone(s.classify(0))
        self.assertIsNone(s.replay(t, "words"))

    def test_cleanup(self):
        old = sys.getprofile()
        marker = lambda *args: None
        try:
            sys.setprofile(marker)
            self.assertIsNone(s.replay(blc.parse("010001101000011010"), "lazy"))
            self.assertIs(sys.getprofile(), marker)
        finally:
            sys.setprofile(old)

    def test_census(self):
        data = s.audit()
        self.assertEqual([sum(v for (m, _), v in data.items() if m == n)
                          for n in range(23, 29)], [52, 70, 116, 209, 531, 847])
