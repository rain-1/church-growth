import csv
import itertools
import unittest

import atlas
import blc
import feedback_ladder as ladder
import growth37
import ranges
from symbolic import lam, replace

CHAMPION = "0100011001101000000101011011001101010"
NEXT = "01000110011001101000000101011011001101010"


def normal(t):
    if type(t) == int:
        return t
    if lam(t):
        return (normal(t[0]),)
    a = normal(t[0])
    if lam(a):
        return normal(replace(a[0], t[1]))
    return a, normal(t[1])


class FeedbackLadder(unittest.TestCase):
    def test_records(self):
        with open("results/records37/laws.csv") as f:
            top = list(csv.DictReader(f))[-5:][::-1]
        self.assertEqual(
            [r["record"] for r in top], ["4886", "4885", "4884", "4883", "4882"]
        )
        self.assertEqual(top[0]["shortest"], CHAMPION)
        podium = [blc.parse(r["shortest"]) for r in top[:3]]
        for x, y in itertools.pairwise(podium):
            self.assertEqual(growth37.compare_feedback(x, y), 1)
        self.assertEqual(blc.encode(ladder.program(1)), CHAMPION)
        self.assertEqual(blc.encode(ladder.program(2)), NEXT)
        self.assertEqual(ranges.lookup(NEXT)[:2], (225915566, "yes"))

    def test_levels(self):
        for k in range(6):
            small = ladder.program(k)
            large = ladder.program(k, (0, (0, 0)))
            higher = ladder.program(k + 1)
            self.assertEqual(len(blc.encode(small)), 33 + 4 * k)
            self.assertEqual(len(blc.encode(large)), len(blc.encode(higher)))
            self.assertEqual(ladder.compare(small, large), -1)
            self.assertEqual(ladder.compare(higher, large), 1)
            self.assertEqual(ladder.compare(small, small), 0)
            for program in (small, large):
                for i in (0, 1):
                    a = atlas.numeral(i)
                    self.assertEqual(normal((program, a)), a)

    def test_limits(self):
        first = ladder.program(1)
        for t in (
            ladder.program(2, ((0, 0), 0)),
            ladder.program(3, 0),
            (0,),
            ((0,), (0,)),
        ):
            self.assertIsNone(ladder.compare(first, t))
        # At input 4 the exponent of 256 after four base-row calls is 256^4.
        self.assertEqual(8 * 256**4, 2**35)
