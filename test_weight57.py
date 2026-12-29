"""Cross-check the weighted normal-order evaluator against ordinary substitution."""
import unittest
import sys

from ascent_scan import check_size
from normal_size import trees
from second57 import rows
from tick_census import Budget, contexts, normalize
from verify_61 import encode, parse
from weight57 import score


def nodes(t):
    return 1 if isinstance(t, int) else 1+sum(map(nodes, t))


def zero(t):
    return t-1 if isinstance(t, int) else tuple(map(zero, t))


class Check57(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        before = sys.getrecursionlimit()
        cls.addClassCleanup(sys.setrecursionlimit, before)
        sys.setrecursionlimit(4000)

    def test_short(self):
        successes = 0
        for n in range(4, 23):
            for t in contexts(n, 0, 0):
                try:
                    nf = normalize(t, fuel=3000)
                except (Budget, RecursionError):
                    continue
                self.assertEqual(score(t, cap=1000), (nodes(nf), check_size(nf)), encode(t))
                successes += 1
        self.assertGreater(successes, 1000)
        print("short normal forms", successes)

    def test_erasure_and_capture(self):
        self.assertEqual(score((1,)), (2, 4))
        self.assertEqual(score(((2,),)), (3, 7))
        d = ((1, 1),)
        self.assertIsNone(score((d, d), cap=30))
        self.assertEqual(score((((1,),), (d, d))), (2, 4))
        with self.assertRaises(ValueError):
            score((2,))

    def test_independent_readbacks(self):
        # Independent shared-tree evaluator keeps every de Bruijn index.
        items = list(rows())
        for i in [3, 9, 10, 11, 14, 19, 24, 30]:
            t = parse(items[i-1]["source"])
            self.assertEqual(score(t)[1], trees(zero(t), limit=500000).bits)

    def test_counts(self):
        for i, r in enumerate(rows(), 1):
            if i == 24:
                self.assertEqual(score(parse(r["source"])),
                                 (1185500467163903007496475501859,
                                  4976834135139851983770702461510))
                return
        self.fail("missing row")


if __name__ == "__main__":
    unittest.main()
