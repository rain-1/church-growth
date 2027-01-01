import csv
from functools import lru_cache
import unittest

import blc
import knots664 as k
from atlas import numeral
from test_feedback_ladder import normal


class MovingBase(unittest.TestCase):
    def test_sources(self):
        with open("results/size652/race32.csv") as f:
            rows = [blc.parse(r["program"]) for r in csv.DictReader(f)]
        self.assertEqual(rows[59:61], list(k.BAD))
        self.assertEqual([k.classify(t) for t in rows[59:62]],
                         ["excluded", "excluded", "crossing"])
        self.assertIsNone(k.classify((k.DUP, k.T)))
        self.assertEqual(normal((rows[61], numeral(0))), (0,))
        self.assertEqual(normal((rows[61], numeral(1))), normal((k.T, numeral(1))))

    def test_transitions(self):
        k.check()

    def test_separate_interpreter(self):
        # Evaluate (1) with literal repetitions and no table lookups.
        # Try two independent choices of large power, including odd j=5.
        for u in (9, 10, 11, 12):
            for count in (u, u*u):
                @lru_cache(None)
                def act(i, j):
                    if i == 0:
                        return j
                    t = 0
                    for _ in range(count):
                        t = act(j, t)
                    for a in range(1, i):
                        op, t = t, a
                        for _ in range(count):
                            t = act(op, t)
                    return t
                for i in range(32):
                    for j in range(32):
                        self.assertEqual(act(i, j), k.single(i, j, u % 2))


if __name__ == "__main__":
    unittest.main()
