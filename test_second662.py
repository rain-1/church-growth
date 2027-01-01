import csv
from collections import Counter
from pathlib import Path
import unittest

import blc
import normal_size
import second662


def church(n):
    v = 0
    for _ in range(n):
        v = (1, v)
    return ((v,),)


class Unseeded(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).parent / "results/size652/race32.csv"
        with path.open() as f:
            cls.rows = [blc.parse(r["program"]) for r in csv.DictReader(f)]

    def test_batch(self):
        counts = Counter()
        for p in self.rows:
            proof = second662.classify(p)
            if proof:
                counts[len(blc.encode(p)), proof] += 1
            if proof == "primitive":
                for n in range(3):
                    t = p, church(n)
                    self.assertEqual(normal_size.trees(t).bits, normal_size.closures(t).bits)
        self.assertEqual(counts, {(30, "primitive"): 21, (30, "excluded"): 2,
                                  (31, "primitive"): 22, (32, "primitive"): 39})

    def test_second_block(self):
        sources = [p for p in self.rows if len(blc.encode(p)) == 30]
        bits_at_two = (30, None, 29, 43, 19, None, 65, 48, 62, 71, 168, 40, 24, 376)
        for i, size in enumerate(bits_at_two, 19):
            p = sources[i - 1]
            with self.subTest(i=i):
                if size is None:
                    self.assertEqual(second662.classify(p), "excluded")
                    self.assertEqual(blc.run((p, church(2))).status, "halt")
                else:
                    self.assertEqual(second662.classify(p), "primitive")
                    self.assertEqual(normal_size.trees((p, church(2))).bits, size)

    def test_word_and_clock(self):
        for tree in ((0, (0, 0)), ((0, 0), (0, 0))):
            a = ((1, 1), tree)
            for body in (a, (0, a)):
                step = ((body,),)
                self.assertEqual(second662.classify((((0, 0), (0, step)),)), "excluded")
        # A single occurrence does not regenerate the redex.
        self.assertNotEqual(second662.classify(((0, ((((1, 1), 0),),)),)), "excluded")

    def test_inner_argument_safety(self):
        # F b c = b b. The second inner step would apply a lambda as b.
        self.assertTrue(second662._neutral_contract((((1, 1),),), False))
        self.assertFalse(second662._neutral_contract((((1, 1),),), True))
        # Calling the older x on the payload x is unsafe if x expects a rigid head.
        self.assertFalse(second662._neutral_contract(((0, (1, 1)),), False))
