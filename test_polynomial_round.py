from itertools import product
import unittest

from ait_replay import output
from atlas import numeral
import blc
from blocks_bound import named
from negative42 import free
from shortlist35 import literal, nf, source
from spine_tail import POLICIES, Unknown, trace
from trapped35 import SOURCE, RANK, trapped
import ranges
import word_budget33


class Invariants(unittest.TestCase):
    def test_packed(self):
        for rank, text in [
            (5467537, r"(\x.x x) (\m\a.a (m a m) m)"),
            (5534169, r"(\x.x (x x)) (\m\a.m (m a m))"),
        ]:
            f = named(text)
            self.assertEqual(blc.encode(f), ranges.program(35, rank))
            self.assertEqual(word_budget33.prove(f), "marked")
            self.assertIsNone(word_budget33.prove(f, maps=False))
            self.assertEqual(word_budget33.prove(f, maps=False, pack=True), "marked")
        for f in (r"\m.m (\x.x (\a\b.b a x)) m", r"\m.m (\h\f\y.y h f y) m m m",
                  r"\m.m (\x.x (\a\b.b a m)) m"):
            self.assertIsNone(word_budget33.prove(named(f), maps=False, pack=True))

    def test_trap(self):
        self.assertEqual(blc.encode(SOURCE), ranges.program(35, RANK))
        self.assertTrue(trapped(SOURCE))
        self.assertTrue(trapped(source(5029627)))
        self.assertEqual(literal(nf((SOURCE, numeral(0)))), 0)
        self.assertIsNone(literal(nf((SOURCE, numeral(1)))))
        self.assertIsNone(literal(nf((SOURCE, numeral(2)))))
        self.assertTrue(trapped(named(r"\m.(m m) (\a\b\c.a (a a) c a b) (m m)")))
        for step in (r"\a\b\c.a c b", r"\a\b\c.a a a b", r"\a\b\c.a c a c",
                     r"\a\b\c.b c a b", r"\a\b\c.a (a c) a b"):
            self.assertFalse(trapped(named(r"\m.m (" + step + ") m")))

    def test_readback(self):
        # The recursive marker needs both variables regardless of placement.
        self.assertEqual(free((-1, (1, 0))) & {0, 1}, {0, 1})
        for term in (named(r"\m.m"), named(r"\m.m m"), (numeral(0),),
                     (numeral(1),), (numeral(3),)):
            for policy in POLICIES:
                with self.assertRaises(Unknown):
                    trace(term, *policy)
        with self.assertRaises(Unknown):
            trace((numeral(0),), 2, 1, 0, 3, 1)
        with self.assertRaises(ValueError):
            trace(0, *POLICIES[0])

    def test_small(self):
        # Every observed numeral, including zero, blocks a proof on a covering tail.
        hits = 0
        for bits in range(4, 17):
            for f in blc.generate("bits", bits):
                for n in (2, 3):
                    try:
                        k = output(f, n, limit=5000)
                    except (TimeoutError, ValueError):
                        continue
                    if type(k) is not int:
                        continue
                    hits += 1
                    for d, w in product((1, 2), (1, 2, -2)):
                        with self.assertRaises(Unknown):
                            trace(f, d, w, 1, 1, 500)

        self.assertGreater(hits, 50)

    def test_successes(self):
        for rank, settings, steps in [
            (5037223, (2, 2, 0, 3, 2500), 210),
            (5036461, (2, 1, 1, 0, 15000), 14059),
        ]:
            f = blc.parse(ranges.program(35, rank))
            self.assertEqual(trace(f, *settings), steps)


if __name__ == "__main__":
    unittest.main()
