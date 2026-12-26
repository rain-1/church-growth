import csv
import unittest

import blc
import obstruction42 as o
from symbolic import I, K, D
from negative42 import observe


class WordProofs(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with open('results/strict42.csv') as f:
            cls.terms = {int(r['row']): blc.parse(r['program']) for r in csv.DictReader(f)
                         if r['bits']=='42'}

    def test_exact(self):
        for row in (311,312,320):
            t=self.terms[row]
            self.assertEqual(observe(t,0),0)
            self.assertEqual(o.prove(t),('no','positive-rank',3))
            self.assertEqual([o.rank(t,n) for n in range(1,21)],
                             [max(n-2,0) for n in range(1,21)])
            self.assertIsNone(o.rank(t))
            with self.assertRaises(ValueError):
                o.rank(t,0)

    def test_identity_probe(self):
        # A W = W composed with C_2. Appending a word raises its rank.
        from atlas import numeral
        c=numeral(2)
        a=(((1,(c,0)),),)
        self.assertEqual(o.rank((a,),1),1)
        self.assertEqual(observe((a,),1),'shape')
        for q in range(1,6):
            # λx y. x (a y), with the previous closed a as payload.
            a=(((1,(a,0)),),)
            self.assertEqual(o.rank((a,),1),q+1)
            self.assertEqual(o.rank(((a,c),),1),q)
        # Without a bare copy of x the rank identity does not hold.
        drop=((((1,c),0),),)
        self.assertIsNone(o.rank((drop,),1))
        self.assertIsNone(o.rank((I,),1))
        self.assertIsNone(o.rank((D,),1))

    def test_spine_constraints(self):
        # The number of wrappers must be paid for even at a zero seed.
        pre=(((1,(1,)),),)
        dup=((((1,0),0),),)
        self.assertEqual(o.spine((((0,pre),(0,D)),o.ZERO)), 'paired-pop')
        self.assertIsNone(o.spine((((0,pre),(0,(0,D))),o.ZERO)))
        self.assertIsNone(o.spine((((0,dup),(0,(0,K))),0)))
        self.assertIsNone(o.spine((((0,(0,pre)),(0,D)),0)))
        self.assertFalse(o.numeric(I))

    def test_positives(self):
        for row in (88,89,91,92,93,94,101,102,104,107,117,118,119,141,142,
                    143,144,172,181,184,185,188,193,194,195,196,211,216,
                    233,236,262,290,293):
            t=self.terms[row]
            self.assertEqual(o.prove(t)[0],'yes',row)
            for n in range(6):
                z=observe(t,n,4096)
                if z is None and n>0:continue
                self.assertIs(type(z),int,(row,n,z))


if __name__=='__main__':
    unittest.main()
