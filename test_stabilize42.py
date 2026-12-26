"""Symbolic feedback proofs and independent finite checks."""
import unittest

from feedback42 import transitions
from stabilize42 import (I, J, Outside, Proof, audit, discover, induction, laws,
                         periodic, sample, synthesize)


class Symbolic(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rule = sample()

    def test_training(self):
        self.assertEqual(self.rule,(3,{(0,0),(0,1),(1,1),(1,2),(2,2)}))
        for bad in [{}, {(1,1):None}, {(0,0):True,(0,1):False}]:
            with self.assertRaises(Outside):
                discover(bad)

    def test_scope(self):
        with self.assertRaises(Outside):
            Proof(lambda a,b: None).cycle(I,J,False)
        p = Proof(periodic(*self.rule,i=2,j=1))
        self.assertEqual(p.cycle(I,J,False),(I-1,))
        self.assertTrue(p.applies(lambda a,b:True,i=2,j=3))
        self.assertFalse(p.applies(lambda a,b:False,i=2,j=3))
        self.assertFalse(p.applies(lambda a,b:True,i=1,j=3))
        self.assertFalse(p.applies(lambda a,b:None,i=2,j=3))

    def test_conditional(self):
        results = list(laws(self.rule))
        self.assertEqual(len(results),18)
        for i,j,q,path,p in results:
            if (i,j)==(0,0):
                self.assertEqual(path,(I-3,))
            elif (i,j)==(1,2):
                self.assertEqual(path,(J-(1 if q else 2),I-1))
            else:
                self.assertEqual(path,(I-1,))
            self.assertEqual(p.max_steps,len(path))

    def test_induction(self):
        with self.assertRaises(Outside):
            induction(self.rule,3,(),budget=1)
        allowed,leaves = synthesize(self.rule)
        self.assertEqual(allowed,(0,2))
        self.assertEqual(len(leaves),11)
        splits = {}
        for gap,residue,case,result,p in leaves:
            self.assertLessEqual(p.bounds['i'],8)
            self.assertEqual(p.max_steps,1)
            if gap:
                self.assertIs(result,residue!=(0 if gap==1 else 2))
            else:
                self.assertEqual(result,(I-(3 if residue==0 else 1),))
            for (a,b),bit in case.items():
                self.assertEqual(b.delta-a.delta,3)
                self.assertEqual((residue+b.delta)%3,1)
                splits.setdefault((gap,residue),set()).add(bit)
        self.assertEqual(splits,{(2,1):{False,True},(2,2):{False,True}})

    def test_base(self):
        for bit in (0,1):
            act = transitions(bit)
            try:
                def R(a,b):
                    return act(2*a,False,2*b,False)==act(2*b,False,2*a,False)==(0,)
                self.assertFalse(R(3,6))
                for i in range(1,12):
                    h = 2*i-(5 if i%3==0 else 1)
                    self.assertEqual(act(2*i,False,2*i+1,False),(h,))
                    self.assertEqual(act(2*i,False,h,True),(h,))
                    if i>=2:
                        self.assertEqual(R(i-1,i),i%3!=0)
                    if i>=3:
                        self.assertEqual(R(i-2,i),i%3!=2)
            finally:
                act.cache_clear()

    def test_replay(self):
        self.assertEqual(list(audit(180)),[(0,60061,64800),(1,60072,64800)])
