import csv
import unittest

import blc
from atlas import numeral
from blocks_bound import named
from last_loss import contract
import strict39


def normal(t):
    for _ in range(5000):
        u = contract(t)
        if u is None:
            return t
        t = u
    raise AssertionError("unexpectedly long beta reduction")


class Strict39(unittest.TestCase):
    def test_archive(self):
        positive = {258, 276, 295, 347, 360, 361, 364, 371, 372, 380}
        expected = {(39, c): ("yes", None) for c in positive}
        expected.update({(39, 212): ("no", 7), (39, 281): ("no", 3)})
        for c in (298, 300, 440, 453, 502, 862):
            expected[40, c] = "no", 5 if c in (502, 862) else 3
        with open("results/ordinal40.csv") as f:
            for r in csv.DictReader(f):
                key = int(r["bits"]), int(r["case"])
                if key in expected:
                    t = blc.parse(r["program"])
                    self.assertEqual(r["strict"], "conditional")
                    status, rule = strict39.prove(t)
                    self.assertEqual((status, strict39.FAILURE.get(rule)), expected.pop(key))
                    self.assertEqual(strict39.prove(((0,), t)), (status, rule))
        self.assertFalse(expected)

    def test_height(self):
        t = named(r"\n.n (n (\a\b.b (b n a)) n) n")
        self.assertEqual(strict39.trace(t), [(0, 7), (6, 61), (5, 61), (0, 67),
                                             (6, 61), (5, 61), (0, 67), (6, 61)])
        self.assertIsNone(strict39.trace(named(r"\n.n (n (\a\b.b b) n) n")))
        self.assertIsNone(strict39.prove(named(r"\n.n (n (\a\b.a b) n) n")))
        collapse = named(r"\n.n (n (\a\b.b n) n) n")
        self.assertEqual(strict39.trace(collapse)[-1][0], 0)
        self.assertNotEqual(strict39.prove(collapse), ("no", "rigid-height"))

    def test_schemas(self):
        f = named(r"\n.n (n (\a\b.a (\c.c b) b)) (\a.n) n")
        self.assertEqual(strict39.prove(f), ("yes", "descending-stack"))
        h = named(r"\n.n (\b.b (\c\d.d c) n) Z")
        self.assertFalse(strict39.restart(h))
        self.assertFalse(strict39.restart(named(r"\n.n n n (\b.b (\c\d.d c) n) Z")))
        self.assertTrue(strict39.restart(named(r"\n.n (n (n (\b.b (\c\d.d c) n))) Z")))
        self.assertIsNone(strict39.prove(named(r"D D")))

    def test_two_clocks_at_one(self):
        a = strict39.TWO_CLOCKS[1]
        m = numeral(1)
        x1 = normal((a, m))
        x2 = normal((a, x1))
        self.assertEqual(normal((x1, x1)), m)
        self.assertEqual(normal((x2, m)), x1)
        self.assertEqual(normal((x2, x1)), m)

    def test_boolean_columns(self):
        z, e, m = numeral(0), (0,), numeral(1)
        for t, rule in strict39.YES.items():
            if rule not in ("boolean-argument", "boolean-operator"):
                continue
            x = e if rule == "boolean-argument" else m
            for _ in range(3):
                x = normal((t[1], x))
                for b in (e, z, x):
                    self.assertIn(normal((x, b)), (z, e))
