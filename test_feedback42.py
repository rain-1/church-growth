import unittest

import blc
import feedback42 as f
from arithmetic import I, M, R, it


class Feedback(unittest.TestCase):
    def test_source(self):
        self.assertTrue(f.total(blc.parse(f.SOURCE)))
        self.assertFalse(f.total((it(R,M),)))
        self.assertFalse(f.total((I,)))

    def test_height_not_size(self):
        self.assertEqual(f.check(130,None)[:2], (130,(0,128)))
        for result in f.replay(130):
            self.assertEqual(result[:2],(None,()))

    def test_laws(self):
        for parity in (0,1,None):
            act = f.transitions(parity)
            for i in range(1,20):
                for j in range(20):
                    for p in (False,True):
                        for q in (False,True):
                            answers = act(i,p,j,q)
                            self.assertTrue(answers)
                            for h in answers:
                                self.assertLess(h,max(i,j))
                                self.assertEqual(h%2,(1-i%2)*(j%2))
            act.cache_clear()
