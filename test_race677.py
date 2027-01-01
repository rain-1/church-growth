import csv
from collections import Counter
import unittest

from atlas import numeral
import blc
from blocks_bound import named
import height675
import race677 as r
from test_feedback_ladder import normal


class Championship(unittest.TestCase):
    def test_tables(self):
        with (r.OUT / "rivals.csv").open() as f:
            self.assertEqual(list(csv.reader(f))[1:], [list(map(str, row)) for row in r.rivals()])
        with (r.OUT / "earlier.csv").open() as f:
            earlier = list(csv.DictReader(f))
        self.assertEqual(Counter(x["bits"] for x in earlier), {"31": 132, "32": 210})
        self.assertEqual(len({x["program"] for x in earlier} | {x[2] for x in r.rivals()}), 421)
        for row in earlier:
            self.assertEqual(height675.classify(blc.parse(row["representative"])),
                             (row["rule"], row["bound"]))

    def test_paths(self):
        self.assertEqual(height675.degree(named(r"\m.m (\a\b.b (a (\c.c b)))")), 1)
        self.assertIsNone(height675.degree(named(r"\m.m m (\a\b.b (a (\c.c b)))")))
        self.assertIsNone(height675.degree(named(r"\m.m (\a\b\c.a (a b)) m")))
        self.assertIsNone(height675.classify(r.J))
        self.assertIsNone(height675.classify(r.S))
        self.assertIsNone(height675.classify(r.Q))

    def test_sources(self):
        self.assertEqual([blc.encode(t) for t in (r.P, r.Q, r.J, r.S)], [
            "010001100110100000010111010110",
            "0100011010000001011100111010110",
            "00010110000101100000011011011010",
            "00010110000101101100000011011010",
        ])
        self.assertIsNone(r.classify(r.J))
        self.assertEqual(r.classify(r.S), "shifted-J")

    def test_shift_open(self):
        # Expose the operand stream with a fresh seed and a fresh original M.
        left = named(r"\m\x.x m (\a\b.b a)")
        right = named(r"\m\x.x (\a\b.b a) m")
        rev = named(r"\a\b.b a")
        x, y = 0, (0, 1)
        for _ in range(32):
            x = normal(((left, 1), x))
            self.assertEqual(x, normal((y, rev)))
            y = normal(((right, 1), y))
            self.assertEqual(normal((x, 1)), y)
        # Exact unshared size of R^p under a binder.
        for p in range(1, 21):
            self.assertEqual(len(blc.encode(normal((numeral(p), rev)))), 4 + 7*p)

    def test_old_specials(self):
        for t, name in height675.SPECIAL.items():
            self.assertEqual(height675.classify(t), (name, "primitive"))
            if name == "peel":
                for n in range(2, 6):
                    self.assertEqual(normal((t, numeral(n))), (numeral(n),))
            if name == "neutral-tower":
                for n in (1, 2):
                    levels = [0]
                    for _ in range(n**n):
                        levels.append(normal((named(r"\a\b.b a"), levels[-1])))
                    body = 1, levels[-1]
                    for a in reversed(levels[:-2]):
                        body = body, a
                    self.assertEqual(normal((t, numeral(n))), (((0, body),),))


if __name__ == "__main__":
    unittest.main()
