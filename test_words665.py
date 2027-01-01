import csv
import unittest
from collections import Counter

import blc
import words665
from atlas import numeral
from normal_size import trees, closures


class Words(unittest.TestCase):
    def test_certificates(self):
        with open("results/size666/ledger.csv") as f:
            rows = [r for r in csv.DictReader(f) if r["queue"] == "words"]
        self.assertEqual(Counter(r["result"] for r in rows),
                         {"primitive": 11, "below-I": 29})
        for row in rows:
            t = blc.parse(row["program"])
            self.assertEqual(words665.rule(t), row["rule"])
            self.assertEqual(words665.classify(t), row["result"])
            self.assertEqual(trees((t, numeral(1))).bits, closures((t, numeral(1))).bits)

    def test_height(self):
        # S x = R x versus S x = R (R x)
        one = (((0, 1),),)
        two = (((0, ((0, 2),)),),)
        self.assertEqual(words665.classify((((0, one), 0),)), "below-I")
        self.assertIsNone(words665.classify((((0, two), 0),)))
        self.assertIsNone(words665.rule((1,)))
        self.assertIsNone(words665.rule(blc.parse("010001100110100000010111010110")))


if __name__ == "__main__":
    unittest.main()
