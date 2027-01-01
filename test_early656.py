import unittest

import blc
from blocks_bound import named
from atlas import numeral
from shortlist35 import nf
import early656 as e


class Early(unittest.TestCase):
    def test_audit(self):
        counts, leaders = e.audit()
        self.assertEqual(leaders, [e.WINNER])
        self.assertEqual(
            dict(counts),
            {
                (23, "affine"): 7,
                (23, "passive"): 27,
                (23, "arrow"): 10,
                (23, "seed"): 3,
                (23, "power"): 5,
                (24, "affine"): 10,
                (24, "passive"): 44,
                (24, "arrow"): 7,
                (24, "seed"): 7,
                (24, "power"): 2,
            },
        )

    def test_templates(self):
        leader = named(r"\m.m m (\a.a a) m")
        self.assertEqual(blc.encode(leader), e.WINNER)
        self.assertIsNone(e.classify(leader))
        self.assertIsNone(e.classify(named(r"\m.m m (\a.a a a) m")))
        self.assertIsNone(e.classify(named(r"\m.m (\a.a a) (\a.a a)")))
        self.assertIsNone(e.classify(0))
        self.assertEqual(e.classify(named(r"\m.m m (\a.a m) m")), "power")
        self.assertEqual(e.classify(named(r"\m.m m (\a.m (a a))")), "passive")
        self.assertEqual(e.classify(named(r"\m.m m (\a\b.a (\c.b))")), "affine")
        self.assertEqual(e.classify(named(r"\m.m (\a\b.b (a m))")), "arrow")
        self.assertEqual(e.classify(named(r"\m.m (\a.a a) m I")), "seed")

    def test_small(self):
        for n in range(2, 5):
            m = numeral(n)
            for s in (r"\m.m (\a\b\c.a c) m", r"\m.m (\a\b.a (\c.b)) m"):
                value = nf((named(s), m))
                expected = m
                for _ in range(n):
                    expected = (expected,)
                if "a c" not in s:
                    expected = n
                    for _ in range(n + 1):
                        expected = (expected,)
                self.assertEqual(value, expected)
            if n == 2:
                self.assertEqual(nf((named(r"\m.m (\a.a a) m I"), m)), (0,))
        for a in range(2, 6):
            for x in range(a + 1, 24):
                self.assertLess(a**x, x**x)


if __name__ == "__main__":
    unittest.main()
