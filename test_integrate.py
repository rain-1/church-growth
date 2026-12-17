"""Replay the 32-bit merge and independently check the published order."""
from collections import Counter
import csv
import gzip
import unittest

import integrate as i
import towers as t


def rows(file):
    with (i.OUT/(file+'.csv')).open() as f:
        return list(csv.reader(f))[1:]


class MergeTests(unittest.TestCase):
    def test_chain(self):
        forms,ranks,programs,edges = i.catalog()
        self.assertEqual(rows('orbits'),[list(map(str,e)) for e in edges])
        self.assertEqual(rows('branches'),[[str(k),v] for k,(_,v) in enumerate(forms,1)])
        self.assertEqual({b:tuple(map(int,r.split())) for b,_,r,_ in rows('recurrences')},programs)
        self.assertEqual([forms[ranks[int(k)]-1][1] for k,_ in i.read('branches')],
                         [v for k,v in i.read('branches')])
        self.assertEqual(len(forms),6142)
        # At the first update 2^n overtakes n^4. This lead persists
        # against y -> n^(y²) from seed 1, but loses to n^x from n.
        self.assertLess(ranks['iter(n, 1, x0 -> (n^(x0*x0)))'],ranks[i.binary])
        self.assertLess(ranks[i.binary],ranks[5637])

    def test_transport(self):
        # T(x)=n^x conjugates x*n^x to x^x with a one-step shift.
        a = i.loop(('*','x',i.E))
        b = i.loop(i.F,finish=('*','x','n'))
        self.assertEqual(t.relation(a,b)[0],1)
        self.assertEqual(t.relation(b,a)[0],-1)
        self.assertEqual(t.relation(a,i.loop(i.F,finish=i.S))[0],-1)
        # B(x^n) = A(x)^n. Vary the clock well outside the inventory.
        for clock in (t.N,t.exp(t.N),t.plus(t.N,t.tower(4))):
            x = i.loop(('^','n',i.S),clock)
            y = t.Orbit(('^','n',('*','n','x')),i.NN,clock,-1,i.E)
            self.assertEqual(t.relation(x,y)[0],0)
        self.assertEqual(t.compare(t.Z,t.tower(50)),1)
        self.assertEqual(t.compare(t.plus(t.Z,t.N),t.Z),1)

    def test_ledger(self):
        remap = dict(rows('remap'))
        added = {b:k for b,k,*_ in rows('recurrences')}
        counts,strict = Counter(),Counter()
        with gzip.open(i.BASE/'programs.csv.gz','rt') as old, gzip.open(i.OUT/'programs.csv.gz','rt') as new:
            a,b = csv.reader(old),csv.reader(new)
            self.assertEqual(next(a),next(b))
            for x,y in zip(a,b,strict=True):
                self.assertEqual(x[:-1],y[:-1])
                self.assertEqual(y[-1],remap[x[-1]] if x[-1] else added.pop(x[0],''))
                if y[-1]:
                    counts[y[-1]]+=1
                if y[2]=='yes':
                    strict[y[-1]]+=1
        self.assertFalse(added)
        self.assertEqual(counts,{k:int(n) for k,_,_,_,_,n,*_ in rows('laws')})
        self.assertEqual(strict,{k:int(n) for k,_,_,n,*_ in rows('numerical')})
        self.assertEqual((len(strict),strict.total(),counts.total()),(633,283278,2105799))

    def test_numerical_pairs(self):
        data = rows('numerical')
        exceptional = {(a,b):w for a,b,reason,w in rows('incomparable')}
        heights = {}
        crossing = ties = 0
        for a,block,h,_,_,x,_ in data:
            xs = list(map(int,x.split()))
            v = xs*(12//len(xs))
            best = 0
            for b,(u,level) in heights.items():
                w = ''.join('AB='[0 if p>q else 1 if p<q else 2] for p,q in zip(u,v))
                if w=='B'*12:
                    best = max(best,level)
                else:
                    self.assertEqual(exceptional.pop((b,a)),w)
                    self.assertNotEqual(len(set(w)),1)
                    if 'A' in w and 'B' in w:
                        crossing += 1
                    else:
                        ties += 1
            self.assertEqual(int(h),best+1)
            heights[a] = v,int(h)
        self.assertEqual((crossing,ties,len(exceptional)),(178,31,0))
        self.assertIn(['6416','6417','crossing','BABABABABABA'],rows('incomparable'))


if __name__ == '__main__':
    unittest.main()
