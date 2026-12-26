import csv
import unittest

import blc
import cancel42 as c
from symbolic import I


class Cancellations(unittest.TestCase):
    def test_pair(self):
        s=(c.PRECOMPOSE,)
        for x in (s,(0,s),((0,0),(0,s))):
            self.assertTrue(c.pair((x,x)))
            self.assertIsNone(c.classify(((x,x),I)))
        self.assertFalse(c.pair((s,(0,s))))

    def test_appender(self):
        def word(*letters):
            g=(1,0)
            for letter in letters:g=(g,letter)
            power=(0,((g,),))
            return power,(c.replace(power,None,shift=1),)
        self.assertTrue(c.appended(word(2,I)))
        self.assertFalse(c.appended(word(I)))
        self.assertFalse(c.appended(word(I,2)))
        self.assertFalse(c.appended(word(1,I)))

    def test_clock(self):
        step=(((0,(2,)),),)
        z=((0,step),c.ZERO)
        d=((0,0),)
        self.assertEqual(c.diagonal(((0,d),z)),'cancel-to-zero')
        self.assertIsNone(c.diagonal(((0,(0,d)),z)))
        self.assertIsNone(c.diagonal(((0,d),((0,(0,step)),0))))

    def test_examples(self):
        with open('results/strict42.csv') as f:
            examples=[r for r in csv.DictReader(f) if r['method']=='cancel42']
        self.assertEqual(len(examples),13)
        for r in examples:
            t=blc.parse(r['program'])
            self.assertEqual(c.prove(t),('yes',r['rule']))
            for n in range(3):
                k=c.observe(t,n,budget=4096)
                if k is None:continue
                self.assertIs(type(k),int)
                if r['rule'] in ('identity-word','cancel-to-zero') and n:
                    self.assertEqual(k,0)
                if (r['bits'],r['row'])==('42','17'):
                    self.assertEqual(k,1)


if __name__=='__main__':
    unittest.main()
