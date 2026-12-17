"""Regression and coverage checks for the complete order."""
import csv
import gzip
import unittest
from collections import Counter

import finish35 as f
import order35 as src
import restart
import towers as t


def read(name):
    return src.read(name,f.OUT)


class Complete35(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.l=f.Ledger().complete()

    def test_feedback(self):
        self.assertEqual(len(self.l.edges),125)
        self.assertEqual(self.l.ids[44],(2012,))
        self.assertEqual(self.l.ids[81],self.l.ids[46])
        self.assertEqual(self.l.ids[42],(2018,))
        clip=self.l.order.index(2067)
        self.assertEqual(self.l.order[clip:clip+4],[2067,'H57','H53',2068])
        # Move an entire initial step on a clock outside the census.
        a=f.parse('iter(n,n,x0->iter((x0*n)-1,n^x0,x1->n^x1))')
        b=f.parse('iter(n,n,x0->iter(x0*n,x0,x1->n^x1))')
        self.assertEqual(restart.shift(a),b)

    def test_powers(self):
        # A product of four powers in an exponent, outside the old ledger.
        e=f.parse('iter(n,n,x0->x0^((x0^n)*x0*x0*x0))')
        p,loop=restart.coordinate(e)
        self.assertEqual(t.compound(p,t.N),t.plus(t.N,t.const(3)))
        self.assertEqual(loop[4],('^','z','z'))
        self.assertIsNone(restart.coordinate(f.parse('iter(n,n,x0->x0^(x0^x0))')))
        self.assertEqual(self.l.changes[2][-1][4],('^','z','z'))
        self.assertEqual(self.l.changes[3][-1][4],('^',('^','x0','x0'),'z'))

    def test_prefix(self):
        self.assertEqual(len(self.l.checks),51)
        for j in [14,16,18,22,23,24]:
            a=self.l.phase(j)
            self.assertIsNone(restart.phase_order(a,a))
        for j,k in [(22,24),(24,23),(73,74),(114,113)]:
            a,b=self.l.phase(j),self.l.phase(k)
            self.assertEqual(restart.phase_order(a,b)[0],-1)
            self.assertEqual(restart.phase_order(b,a)[0],1)
        a,b=self.l.tree(112),self.l.tree(48)
        self.assertIsNone(restart.checkpoint(b,a))
        self.assertEqual(restart.checkpoint(a,b)[0],-1)
        # A longer shared block also works.
        a=f.parse('iter(n,n,x0->x0^iter(n*n,x0,x1->n^x1))')
        b=f.parse('iter(n,n,x0->iter(n*n,n^x0,x1->x0^x1))')
        self.assertEqual(restart.checkpoint(a,b)[0],-1)
        with self.assertRaises(ValueError):
            restart.checkpoint(self.l.tree(75),b)

    def test_members(self):
        remap=dict(read('remap'))
        self.assertEqual(len(set(remap.values())),2131)
        resolved={b:j for _,b,_,j,_ in read('resolutions')}
        self.assertEqual(len(resolved),146)
        counts=Counter()
        with gzip.open(f.OUT/'members.csv.gz','rt') as a,gzip.open(src.OUT/'members.csv.gz','rt') as b:
            new,old=csv.reader(a),csv.reader(b)
            self.assertEqual(next(new),next(old))
            for (code,j),(prev,k) in zip(new,old,strict=True):
                self.assertEqual(code,prev)
                self.assertEqual(j,remap[k] if k else resolved.pop(code))
                counts[j]+=1
        self.assertFalse(resolved)
        self.assertEqual(counts.total(),1625131)
        self.assertEqual(counts,{j:int(n) for j,_,_,n,*_ in read('laws')})

    def test_order(self):
        rows=list(read('laws'))
        self.assertEqual((len(rows),rows[-1][2]),(2239,'2195'))
        self.assertEqual(rows[-1][4],'010001101000000101010110101101010')
        keys={j:int(r) for r,j,_ in read('branches')}
        self.assertEqual([k for k in keys if k.isdigit()],list(map(str,range(1,2119))))
        vs={j:tuple(map(int,r.split())) for j,_,_,_,_,r,_ in rows}
        for label,_,_,j,_ in read('resolutions'):
            self.assertEqual(vs[j],tuple(keys[str(k)] for k in self.l.ids[int(label[1:])]))
        # Check all 2.5 million pairs against an independent dominance test.
        expanded={j:p*(12//len(p)) for j,p in vs.items()}
        inc={(a,b):s for a,b,s in read('incomparable')}
        self.assertEqual(len(inc),5032)
        self.assertEqual(sum('23' in k and 'A' in s and 'B' in s for k,s in inc.items()),2052)
        for i,(j,block,height,*_) in enumerate(rows):
            u=expanded[j]
            lo=min(u)
            best=0
            for a,prev,level,*_ in rows[:i]:
                v=expanded[a]
                if max(v)<lo or all(x<y for x,y in zip(v,u)):
                    best=max(best,int(level))
                else:
                    self.assertEqual(prev,block)
                    s=''.join('A' if x>y else 'B' if x<y else '=' for x,y in zip(v,u))
                    self.assertGreater(len(set(s)),1)
                    self.assertEqual(inc.pop((a,j)),s)
            self.assertEqual(int(height),best+1)
        self.assertFalse(inc)
