import csv
import unittest
from collections import Counter

import blc
from atlas import numeral
from blocks_bound import named
from shortlist35 import nf
import lists659 as l


class Lists(unittest.TestCase):
    def test_partition(self):
        winners, methods = l.audit()
        with (l.size652.OUT / "champions.csv").open() as f:
            self.assertEqual([[str(i), b, t, k] for i, b, t, k in winners],
                             list(csv.reader(f))[1:])
        self.assertEqual([i for i, b, _, _ in winners if len(b) == i],
                         [4, 7, 8, 12, 16, 18, 22, 25, 28, 29])
        self.assertEqual([sum(v for (j, _), v in methods.items() if j == i)
                          for i in range(23, 30)], [52, 70, 120, 214, 566, 911, 2461])
        self.assertEqual(Counter(k for (n, k) in methods if k.startswith("word-")),
                         Counter(l.SPECIAL.values()))
        self.assertEqual(len(set(l.WORDS)), 42)

    def test_winner(self):
        t = named(r"\m.m (\a.a (\b.b a)) m")
        self.assertEqual(blc.encode(t), l.WINNER)
        self.assertIsNone(l.classify(t))
        self.assertIsNone(l.classify(blc.parse("0001011000010110000110101010")))
        self.assertEqual(nf((t, numeral(0))), numeral(0))
        self.assertEqual(len(blc.encode(nf((t, numeral(1))))), 17)

    def test_two(self):
        m = numeral(2)
        for bits in ("0001100101100001101000110", "0001100101100001101100010",
                     "0001011000011011000011010", "0001011000011001101000110",
                     "0001011000011001101100010", "0001011000010110101100010"):
            self.assertEqual(nf((blc.parse(bits), m)), numeral(16), bits)
        for bits, size in (("0001100101100110000011010", 4), ("0001100101011010000011010", 4),
                           ("0001100101011000001101010", 1), ("0001010110000110101000110", 1),
                           ("0001011001100001100011010", 0), ("0001010110100001100011010", 0),
                           ("0001010110011000001101010", 3), ("0001010101101000001101010", 3),
                           ("0001010101100000110101010", 0)):
            expected = m
            for _ in range(size):
                expected = (expected,)
            self.assertEqual(nf((blc.parse(bits), m)), expected, bits)

    def test_fixed_constants(self):
        for bits in ("0001100000011100001101110", "0001100000011100001111010"):
            t = blc.parse(bits)
            goal = nf((t, numeral(1)))
            for n in range(2, 6):
                self.assertEqual(nf((t, numeral(n))), goal)

    def test_shifted_reversals(self):
        for offset, bits in ((1, "0001100101100000011011010"), (2, "0001010110000001101101010")):
            t = blc.parse(bits)
            for n in range(2, 6):
                payload = 5 * n + 6 + 6 * (n - offset)
                self.assertEqual(len(blc.encode(nf((t, numeral(n))))),
                                 4 + n * (payload + 2))

    def test_constant_list(self):
        t = blc.parse("00010110000110000110111010")
        self.assertEqual(l.classify(t), "orbits-constant-list")
        self.assertEqual(nf((t, numeral(2))), numeral(16))


if __name__ == "__main__":
    unittest.main()
