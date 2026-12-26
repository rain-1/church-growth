"""Independent check of the Boolean graph against the set table."""
import unittest
from unittest.mock import patch

from band42 import Reduced, Unresolved
from feedback42 import transitions


class Reduction(unittest.TestCase):
    def test_graph(self):
        for parity in (0,1):
            t = Reduced(parity)
            t.check(96)
            self.assertEqual(t.cycles(96)[1],[(6,0,1),(12,0,1)])
            act = transitions(parity)
            try:
                for a in range(97):
                    for b in range(97):
                        for p in (False,True):
                            for q in (False,True):
                                got = t.height(a,p,b,q)
                                self.assertEqual(act(a,p,b,q),(got,),(parity,a,b,p,q))
                for i in range(1,48):
                    for j in range(1,48):
                        self.assertEqual(t.R(i,j),t.R(j,i))
                        self.assertEqual(t.R(i,j),act(2*i,False,2*j,False)==
                                         act(2*j,False,2*i,False)==(0,))
            finally:
                act.cache_clear()

    def test_counts(self):
        self.assertEqual(Reduced(0).height(24,True,1,True),1)
        self.assertEqual(Reduced(1).height(24,True,1,True),3)

    def test_guards(self):
        with self.assertRaises(ValueError):
            Reduced(None)
        t = Reduced(0)
        with patch.object(t,'height',return_value=1):
            with self.assertRaises(Unresolved):
                t.check(6)
