"""Coverage, independent finite checks and proof replay for sizes 33–34."""
from collections import Counter
import csv
import gzip
import unittest

import blc
import carrier
import higher
import integrate
import lifts
import numerals
import order34
import strata


def read(file):
    with (order34.OUT/(file+'.csv')).open() as src:
        return list(csv.reader(src))[1:]


def ledger(file):
    with gzip.open(order34.OUT/(file+'.csv.gz'),'rt') as src:
        r=csv.reader(src)
        next(r)
        yield from r


class ExtendedCensus(unittest.TestCase):
    def test_second_pass(self):
        certificates=read('resolutions')
        self.assertEqual(len(certificates),145)
        for b,d,r,k in certificates:
            f=blc.parse(b)
            self.assertEqual(higher.decide(f),(d,r,int(k)),b)
            for j in range(6):
                v=numerals.concrete(f,j,2000)
                if d=='yes':
                    self.assertIsNot(v,False,(b,j))
                elif j==int(k):
                    self.assertIsNot(v,True,(b,j))
        self.assertEqual(lifts.model(blc.parse(order34.WIN)),lifts.DPOWER)

    def test_census(self):
        # Check membership against two independent enumeration streams.
        counts=Counter()
        front={b for b,*_ in read('frontier')}
        sizes=Counter()
        members=ledger('members')
        def check(b):
            code,j=next(members)
            self.assertEqual(code,b)
            if j:
                sizes[j]+=1
            else:
                front.remove(b)
        with gzip.open(integrate.OUT/'programs.csv.gz','rt') as src:
            for b,_,d,*_ in csv.reader(src):
                if d=='yes':
                    check(b)
        rows=ledger('strict')
        for n in (33,34):
            for f in blc.generate('bits',n):
                b,d,r,k=next(rows)
                self.assertEqual(blc.encode(f),b)
                counts[n,d]+=1
                if d=='yes':
                    check(b)
                else:
                    self.assertEqual(d,'no')
                    self.assertIn(int(k),range(6))
        self.assertEqual(counts[33,'yes'],220671)
        self.assertEqual(counts[34,'yes'],407845)
        self.assertIsNone(next(rows,None))
        self.assertIsNone(next(members,None))
        self.assertFalse(front)
        self.assertEqual(sizes,{i:int(n) for i,_,_,n,*_ in read('laws')})
        self.assertEqual(sizes.total(),911563)

    def test_order(self):
        vs={int(i):tuple(map(int,r.split()))*(12//len(r.split())) for i,b,h,n,k,r,e in read('laws')}
        heights=strata.layers(vs)
        self.assertEqual(heights,{int(i):int(h) for i,b,h,*_ in read('laws')})
        self.assertEqual((len(vs),max(heights.values())),(1304,1284))
        self.assertLess(vs[1302],vs[1303])
        self.assertLess(vs[1303],vs[1304])
        self.assertEqual(read('laws')[-1][4],order34.WIN)
        self.assertEqual(len(read('orbits')),1518)
        self.assertEqual(len(read('remap')),633)

    def test_carrier(self):
        # Shape proofs on small examples with concrete evaluation as a cross-check.
        for n in range(4,18):
            for f in blc.generate('bits',n):
                result=carrier.prove(f)
                if result:
                    d,k=result
                    for j in (range(2,6) if d=='yes' else (k,)):
                        self.assertIsNot(numerals.concrete(f,j),d!='yes')
