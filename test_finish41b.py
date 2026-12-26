import unittest

import blc
from blocks_bound import named
import finish41b as proof
import ranges


class Finishing(unittest.TestCase):
    def test_table(self):
        for f, rank, status, failure in [
            (proof.PAIR, 221763933, "yes", None),
            (proof.BLOCK, 168241529, "no", 2),
            (proof.STRIP, 163409175, "no", 2),
            (proof.GAP, 170992298, "no", 4)
        ]:
            self.assertEqual(ranges.rank(blc.encode(f)), rank)
            verdict, rule = proof.prove(f)
            self.assertEqual((verdict, proof.FAILURE.get(rule)), (status, failure))
        self.assertIsNone(proof.prove(named(r"\m.(\b.b b) (m m (\a\b.b m a))")))
        self.assertIsNone(proof.prove(named(r"D D")))

    def test_block(self):
        self.assertEqual(proof.small_block(),
                         ([(3, 1), (0, 16), (3, 16), (0, 16), (5, 16), (0, 16)],
                          (0, 16)))

    def test_strips(self):
        self.assertEqual(proof.strip(15), 18)
        self.assertEqual(proof.strip(255), 12)
        with self.assertRaises(ValueError):
            proof.strip(3)

    def test_swaps(self):
        for q in (2, 4, 256):
            for i in (2, 4, 6, 256):
                for d in (1, 3, 255):
                    a, b = i, i+d
                    for _ in range(i-1):
                        self.assertGreaterEqual(b, 2)
                        a, b = b-1, a-1
                    self.assertEqual((a, b), (d+1, 1))
                    next_a, next_b = a, q + a - 1
                    self.assertEqual(next_a % 2, 0)
                    self.assertEqual(next_b - next_a, q-1)
