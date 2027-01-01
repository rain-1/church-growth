import csv
import unittest
from collections import Counter

import blc
import knots664
import race666


class Combined(unittest.TestCase):
    def test_ledger(self):
        with (race666.OUT / "ledger.csv").open() as f:
            rows = list(csv.DictReader(f))
        self.assertEqual(len(set(r["program"] for r in rows)), 102)
        self.assertEqual({r["program"] for r in rows if r["queue"] == "race"},
                         {r["program"] for r in race666.read("race32")
                          if len(r["program"]) == 30})
        tail = [r for r in rows if r["prior"] == "open"]
        self.assertEqual(Counter(r["result"] for r in tail),
                         {"excluded": 8, "primitive": 40, "crossing": 1})
        self.assertEqual([r["program"] for r in rows if r["result"] == "crossing"],
                         [knots664.RIVAL])
        for r in rows:
            t = blc.parse(r["program"])
            if r["report"] != "657":
                self.assertEqual(getattr(race666, {
                    "661": "first661", "662": "second662", "663": "seed663",
                    "664": "knots664", "665": "words665"
                }[r["report"]]).classify(t), r["result"])

    def test_transfer(self):
        with (race666.OUT / "transfer.csv").open() as f:
            rows = list(csv.reader(f))[1:]
        self.assertEqual(rows, [[str(x) for x in r] for r in race666.transfer()])
        self.assertEqual(Counter(len(b) for b, *_ in rows), {31: 23, 32: 45})


if __name__ == "__main__":
    unittest.main()
