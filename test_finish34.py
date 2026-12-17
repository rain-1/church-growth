"""Regression checks on the growth proofs and published join."""
import csv
import gzip
import unittest
from collections import Counter

import atlas
import blc
import diagonals
import finish34 as f
import races
import strata


def read(name):
    with (f.OUT/(name+'.csv')).open() as src:
        return list(csv.reader(src))[1:]


class Growth(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ledger=f.Ledger().complete()

    def test_compiler(self):
        high={k:v for k,b,v in f.cases() if k.startswith('D') and v}
        self.assertEqual(len(high),17)
        self.assertEqual(set(high.values()),set(diagonals.ORDER))
        self.assertEqual(high['D113'],high['D114'])
        self.assertEqual(high['D51'],'B[(n^n),n](n)')
        # A different body with one more self-power raises the level again.
        body=(((((0,0),0),1),0),0)
        step,out=diagonals.compile_self((atlas.DUP,((body,),)))
        self.assertEqual(step,'(x^h[i,u]^(x^(x^x))(x))')
        self.assertEqual(out,'h[(n^(n^n)),n](n)')
        self.assertIsNone(diagonals.compile_self((atlas.DUP,atlas.DUP)))

    def test_tree_clocks(self):
        left=right=0
        previous=None
        for m in range(1,15):
            for tree,success in [(left,m%2==0),(right,m>=2)]:
                body=(((tree,1),0),0)
                f=atlas.DUP,((body,),)
                clock=diagonals.tree_clock(f)
                self.assertEqual((clock.leaves,clock.accepts_zero),(m,success))
                self.assertEqual(len(blc.encode(f)),25+4*m)
                self.assertEqual(atlas.point(f,0,5000),6 if success else 4)
                self.assertEqual(atlas.point(f,1,5000),11)
                self.assertIsNotNone(diagonals.compile_self(f))
                if previous:
                    self.assertEqual(clock.compare(previous),1)
            previous=clock
            left,right=(left,0),(0,right)
        self.assertIsNone(diagonals.tree_clock((atlas.DUP,atlas.DUP)))

    def test_pair_clocks(self):
        import pairs
        from arithmetic import M, P, it
        self.assertEqual(self.ledger.laws["D68"],("m1","l"))
        self.assertEqual(self.ledger.laws["D110"],("mm","m"))
        self.assertEqual(self.ledger.laws["D48"],(4693,3104))
        # Extra clock and trailing operands outside the census.
        expr=it(pairs.LIST_M,M,(M,P))
        program=(((expr,M),M),)
        self.assertEqual(pairs.extract(program),
            ("n^(n^E^floor(((n^n)^n)/2)(n))","n^E^(floor(((n^n)^n)/2)+1)(n)"))

    def test_small_orbits(self):
        terms={name:blc.parse(bits) for name,bits,_ in f.cases()}
        # Distinguish single and double trailing operands even at input two.
        for k,j in [("D17",5759),("D92",5759),("D16",5774),("D42",5774),
                    ("D72",5774),("D73",5774)]:
            self.assertEqual(self.ledger.laws[k],(j,))
            self.assertEqual(atlas.point(terms[k],2,2000),26 if j==5759 else 86)

    def test_simple_outputs(self):
        checked=0
        for k,b,_ in f.cases():
            if not k.startswith('D'):
                continue
            keys=self.ledger.laws[k]
            for n in (8,9,10,11):
                branch=keys[n%len(keys)]
                if branch not in (2,131,3104):
                    continue
                a=atlas.point(blc.parse(b),n,2200)
                if type(a)==int:
                    self.assertEqual(a,5*{2:0,131:n,3104:n**n}[branch]+6,(k,n))
                    checked+=1
        self.assertGreater(checked,20)
        self.assertEqual(self.ledger.laws['D112'],(3104,131))

    def test_symbolic_edges(self):
        for name,rows in [('prefixes',self.ledger.prefixes),('races',self.ledger.race_edges),
                          ('orbits',self.ledger.edges)]:
            self.assertEqual(read(name),[list(map(str,r)) for r in rows])
        self.assertEqual(len(self.ledger.race_edges),77)
        self.assertEqual(self.ledger.laws['C58'],self.ledger.laws['C102'])
        # A tie at the first update need not survive the second.
        a,b=[f.parse(self.ledger.labels[k]) for k in ['C53','C4']]
        self.assertEqual(races.initial(a),races.initial(b))
        self.assertEqual(races.tied(a,b),(-1,'decoration'))

    def test_members(self):
        l=self.ledger
        ranks={k:j for j,k in enumerate(l.order,1)}
        ids={tuple(map(int,r.split())):j for j,_,_,_,_,r,_ in read('laws')}
        def lookup(p):
            return ids[tuple(ranks[k] for k in p)]
        remap={j:lookup(p) for j,p in l.legacy.items()}
        self.assertEqual(remap,dict(read('remap')))
        pending={b:lookup(l.laws[k]) for k,b,_ in f.cases()}
        self.assertEqual(pending,{b:j for k,b,j,v in read('resolutions')})
        counts=Counter()
        with gzip.open(f.SRC/'members.csv.gz','rt') as old,gzip.open(f.OUT/'members.csv.gz','rt') as new:
            rows=zip(csv.reader(old),csv.reader(new),strict=True)
            next(rows)
            for (b,j),(code,k) in rows:
                expected=remap[j] if j else pending.pop(b)
                if (b,expected)!=(code,k):
                    self.fail(b)
                counts[k]+=1
        self.assertFalse(pending)
        self.assertEqual(counts.total(),911794)
        self.assertEqual(counts,{j:int(n) for j,_,_,n,*_ in read('laws')})

    def test_order(self):
        table=read('laws')
        vs={j:tuple(map(int,r.split()))*(12//len(r.split())) for j,b,h,n,k,r,e in table}
        self.assertEqual(strata.layers(vs),{j:int(h) for j,b,h,*_ in table})
        self.assertEqual(strata.blocks(vs,len(self.ledger.order)+1),{j:int(b) for j,b,*_ in table})
        self.assertEqual(len(vs),1445)
        self.assertEqual(table[-1][4],'010001101000000101010110101101010')
        self.assertEqual(sum(int(row[3]) for row in table[-16:]),17)
        self.assertTrue(all(max(v)<min(vs[table[-1][0]]) for v in list(vs.values())[:-1]))
        inc={(a,b):s for a,b,s in read('incomparable')}
        for j,(a,x) in enumerate(vs.items()):
            for b,y in list(vs.items())[j+1:]:
                if x[0]<y[0] and len(set(x))==len(set(y))==1:
                    continue
                s=''.join('A' if m>n else 'B' if m<n else '=' for m,n in zip(x,y))
                if s!='B'*12:
                    self.assertEqual(inc.pop((a,b)),s)
        self.assertFalse(inc)
