from collections import Counter
import csv
import gzip
from multiprocessing import Pool
import sys
import unittest

import blc
import census40 as census
import dag38
import delay40
import families40
import observe40
import ranges
import resolve40
import stack40
import tier35
from arithmetic import KM,M,R,it


def replay(row):
    rank,j,b,t,r,k,x=row
    assert ranges.rank(b)==int(rank)
    assert ranges.program(len(b),int(rank))==b
    f=blc.parse(b)
    g=tier35.simplify(f)
    if r in ('stack','automaton','raw-stack','raw-automaton'):
        assert t=='yes' and k=='8'
        h=f if r.startswith('raw-') else g
        test=stack40.prove if r.endswith('stack') else observe40.prove
        assert test(h),b
        for i in range(8):
            assert resolve40.probe(g,i)=='+' or resolve40.probe(h,i)=='+',b
    if r in ('ranks','pair-I','word-I','long-clock'):
        assert t=='yes' and families40.decide(g)==r
        assert all(resolve40.probe(g,i)=='+' for i in range(2))
    if r=='probe40':
        assert t=='no' and resolve40.probe(g,int(k))=='-'
    if r=='same-reduct':
        assert g==tier35.simplify(blc.parse(x))
    if r=='transfer':
        assert g==tier35.simplify(blc.parse(x))


class Census40(unittest.TestCase):
    def test_order(self):
        for n in range(4,26):
            a=list(blc.generate('bits',n))
            self.assertEqual(len(a),ranges.size(n))
            for i in range(0,len(a),101):
                self.assertEqual(list(ranges.terms(n,i,min(i+101,len(a)))),a[i:i+101])

    def test_ledger(self):
        for n in (39,40):
            root=census.out(n)
            with (root/'summary.csv').open() as src:
                summary=next(csv.DictReader(src))
            with gzip.open(root/'strict.bin.gz','rb') as src:data=src.read()
            self.assertEqual(len(data),ranges.size(n))
            stats=Counter()
            labels={}
            for i,t,r,k,c in list(census.rows(root/'labels.csv'))[1:]:
                self.assertEqual(data.count(int(i)),int(c))
                labels[int(i)]=t,r,k
                stats[t]+=int(c)
            self.assertEqual(stats.total(),len(data))
            self.assertEqual(stats,{t:int(summary[t]) for t in ('yes','no','open')})
            cases=list(census.rows(root/'resolutions.csv'))[1:]
            self.assertEqual(len(cases),int(summary['initial_open']))
            self.assertEqual(len(set(row[0] for row in cases)),len(cases))
            front=list(census.rows(root/'frontier.csv'))[1:]
            self.assertEqual([row[1] for row in front],[r[2] for r in cases if r[3]=='open'])
            self.assertEqual(len(front),stats['open'])
            for rank,j,b,t,r,k,x in cases:
                self.assertEqual(labels[data[int(rank)]],(t,r,k))
            with Pool(8) as pool:pool.map(replay,cases,chunksize=20)

    def test_independent_clocks(self):
        for h in range(1,10):
            x=KM
            for _ in range(h):x=R,x
            t=KM
            for c in range(1,12):
                t=x,t
                for n in range(2,18):
                    expected='+' if delay40.succeeds(n,h,c) else '-'
                    self.assertEqual(dag38.classify(((t,M),),n,64),expected,(n,h,c))

    def test_delay(self):
        f=blc.parse(delay40.PROGRAM)
        self.assertEqual(f,((it(it(R,KM),KM),M),))
        self.assertEqual(ranges.lookup(delay40.PROGRAM),(60758068,'no','dag','38'))
        for n in range(46):
            expected='+' if delay40.diagonal(n) else '-'
            self.assertEqual(dag38.classify(f,n,64),expected,n)
        limit=sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(12000)
            for n in range(2,501):
                expected=delay40.diagonal(n)
                self.assertEqual(delay40.succeeds(n,n,n),expected)
                self.assertEqual(delay40.trace(n,max(n+4,64))[-1][0]==-1,expected,n)
        finally:sys.setrecursionlimit(limit)
        self.assertEqual([n for n in range(123) if not delay40.diagonal(n)],[38,98,122])
        a,b=delay40.density_bounds(31)
        self.assertLess(0.02567684237525,a)
        self.assertLess(b,0.02567684237528)
