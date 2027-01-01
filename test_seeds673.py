"""Finite regressions for the fixed-clock word fragment in note 673."""
from collections import Counter
import csv
import unittest

import blc
from blocks_bound import named
from word_budget33 import bounded_size, full_size


class FixedClocks(unittest.TestCase):
    def test_frontier(self):
        with open("results/size670/rivals.csv") as f:
            rows = list(csv.DictReader(f))
        counts = Counter()
        index = Counter()
        unknown = []
        for r in rows:
            n = int(r["bits"])
            index[n] += 1
            family = bounded_size(blc.parse(r["program"]))
            counts[family] += 1
            if family is None:
                unknown.append((n, index[n]))
        self.assertEqual(counts, {"marked": 43, "right": 4, "shell": 22, None: 10})
        self.assertEqual(unknown, [(31, 13), (31, 18), (31, 24), (32, 26),
                                   (32, 31), (32, 40), (32, 47), (32, 48),
                                   (32, 49), (32, 54)])

    def test_higher_clocks(self):
        for d in range(1, 8):
            body = r"(\a.a (\b.b (b a)))"
            for _ in range(d):
                body = "(m " + body + ")"
            self.assertEqual(bounded_size(named(r"\m." + body + " m")), "marked")
        # A map returning a map escapes the restricted calculus.
        t = named(r"\m.m (\a.a (\b\c.c b) m) m")
        self.assertIsNone(bounded_size(t))
        self.assertIsNone(bounded_size((1,)))
        self.assertIsNone(bounded_size(named(r"\m.m"), budget=0))

    def test_coarse_vs_sharp(self):
        t = named(r"\m.m (\a.m a) (\a.a (\b.a)) m")
        self.assertEqual(full_size(t), "marked")
        self.assertIsNone(bounded_size(t))


if __name__ == "__main__":
    unittest.main()
