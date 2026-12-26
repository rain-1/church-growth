import csv
import unittest
from unittest.mock import patch

import blc
import depth42 as d
from symbolic import I


def make(r, a, counts):
    t=1
    for _ in range(r):
        t=(0,t)
    step=(((t,0),),)
    for count in reversed(counts):
        step=(count,step)
    return step,((I if a==I else 1),)


class Depth(unittest.TestCase):
    def test_comparison(self):
        for r in range(1,6):
            for a in (I,0):
                x=make(r,a,[0])
                y=make(r,a,[(0,0),0])
                self.assertEqual(d.returns((x,y)),a)
                self.assertEqual(d.returns((x,(x,y))),a)
                self.assertIsNone(d.returns((y,x)))
                self.assertIsNone(d.returns((x,make(r+1,a,[0]))))
                self.assertIsNone(d.returns((x,make(r,0 if a==I else I,[0]))))
        self.assertIsNone(d.depth(make(0,I,[0])))
        self.assertIsNone(d.depth(make(2,0,[])))

    def test_binders(self):
        # Distinguish the strict zero K I from I, and require a literal at zero.
        x=make(3,I,[0])
        self.assertIsNone(d.prove(((x,x),)))
        with patch.object(d,'observe',return_value=None):
            self.assertIsNone(d.prove((((x,x),),)))
        self.assertIsNone(d.staircase(((0,0),I)))

    def test_guard(self):
        def wrapped(p,operand=((1,0),)):
            step=(((p,((1,0),)),),)
            return ((((1,step),1),operand),)
        self.assertTrue(d.guarded(wrapped(((3,1),3))))
        self.assertFalse(d.guarded(wrapped((3,2))))  # captures f
        self.assertFalse(d.guarded(wrapped((3,0))))  # captures b
        self.assertFalse(d.guarded(wrapped((3,I))))
        self.assertFalse(d.guarded(wrapped((3,1),I)))

    def test_examples(self):
        with open('results/strict42.csv') as f:
            examples={int(r['row']):r for r in csv.DictReader(f)
                      if r['bits']=='42' and r['method']=='depth42'}
        self.assertEqual(set(examples),{2,11,12,16,18,19,26})
        for row,r in examples.items():
            t=blc.parse(r['program'])
            self.assertEqual(d.prove(t),('yes',r['rule']))
            for n in range(3):
                k=d.observe(t,n,budget=4096)
                if k is not None:
                    self.assertIs(type(k),int)
                    if row!=16 and n:
                        self.assertEqual(k,0 if row in (2,11,12) else n)


if __name__=='__main__':
    unittest.main()
