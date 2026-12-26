"""Regression checks for the families and orbit witness of note 232."""
import csv
from pathlib import Path
import unittest

import blc
from diagonal42 import D, I, K, ZERO, frame, prove, staircase, trace
from negative42 import observe


class DiagonalTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with Path(__file__).with_name("results").joinpath("strict42.csv").open() as f:
            cls.cases = {int(r["row"]): blc.parse(r["program"])
                         for r in csv.DictReader(f) if r["bits"] == "42"}

    def test_positive_families(self):
        rows = {
            "wrapped-probe": [34, 191, 234],
            "even-diagonal": [36],
            "zipped-stacks": [51],
            "paired-diagonal": [86],
            "wrapped-countdown": [217],
            "double-countdown": [233],
            "bounded-suffix": [92, 144, 216, 231, 232, 290, 293],
            "nested-suffix": [94, 142, 172, 175, 181, 182, 188, 262],
            "strip-all": [101, 102, 143, 211],
        }
        for rule, group in rows.items():
            for i in group:
                with self.subTest(row=i):
                    t = self.cases[i]
                    self.assertEqual(prove(t), ("yes", rule))
                    for n in range(5):
                        output = observe(t, n, budget=4096)
                        if n < 2 or output is not None:
                            self.assertIs(type(output), int, (i, n, output))

    def test_negative_families(self):
        for i in (154, 297):
            self.assertEqual(prove(self.cases[i]), ("no", "odd-diagonal", 3))
        self.assertEqual(prove(self.cases[98]), ("no", "diagonal-orbit", 10))
        self.assertEqual([observe(self.cases[98], i, 4096) for i in range(2)], [0, 1])
        self.assertEqual([trace(i, 3)[0][-1][0] for i in range(2, 10)], [-1] * 8)
        states, cycles = trace(10, 3)
        self.assertEqual(states, [(9, 1), (7, 40), (6, 40), (5, 40)])
        self.assertEqual(max(t for t, _ in cycles), 4)
        self.assertEqual({q for _, q in cycles}, {2, 3, 5, 6})

    def test_guards(self):
        self.assertIsNone(frame((((1, 0), (1,)),)))  # K b too late
        self.assertIsNone(frame((((1, 0), 1),)))  # depends on a
        j = ((((1, 0), 0),),)
        ok = ((0, j), (0, K))
        self.assertEqual(staircase(ok, ZERO), "strip-all")
        self.assertIsNone(staircase(ok, ZERO, True))
        self.assertIsNone(staircase(((0, j), (0, (0, K))), ZERO))
        self.assertIsNone(staircase(((0, j), (0, D)), I))


if __name__ == "__main__":
    unittest.main()
