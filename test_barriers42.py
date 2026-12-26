"""Shared finite base and the first boundary beyond the 87 proofs."""
import sys
import unittest

from band42 import Reduced
from stabilize42 import barriers


class Boundaries(unittest.TestCase):
    def test_inductions(self):
        self.assertEqual(list(barriers()),[(g,3*g+2) for g in range(3,262,3)])

    def test_base_and_next_gap(self):
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(max(old,10000))
            for bit in (0,1):
                t = Reduced(bit)
                try:
                    t.check(804)
                    for residue in (0,2):
                        # The corresponding C++ codec entries predict zero
                        # in both orders, since the residues are identical.
                        self.assertEqual(t.height(120+2*residue,False,
                                                  150+2*residue,False),0)
                    for i in range(100,400):
                        for j in range(max(100,i-261),i):
                            self.assertEqual(t.R(i,j),{i%3,j%3}!={0,2},(bit,i,j))
                    pair = (t.height(274,False,802,False),
                            t.height(802,False,274,False))
                    self.assertEqual(pair,(268,796) if bit else (0,0))
                finally:
                    t.even.cache_clear()
                    t.odd_result.cache_clear()
        finally:
            sys.setrecursionlimit(old)
