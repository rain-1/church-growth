"""Replay new proofs and check the expanded record order."""
from collections import Counter
import unittest
import blc
import feedback36 as fb
import lift36
import place36 as p
import records as r
import records36 as a


class Records36(unittest.TestCase):
    def test_shift(self):
        def envelope(*js):
            return tuple((x//p.SCALE,d) for x,d in a.record(tuple(j*p.SCALE for j in js)))
        self.assertEqual(envelope(68,9,38,9,38,9),tuple((68,i) for i in range(6)))
        self.assertEqual(envelope(81,68),((81,0),(68,0))*3)
        self.assertEqual(envelope(81,9),((81,0),(81,1))*3)
        self.assertEqual(envelope(102,9,68),((102,0),(102,1),(102,2))*2)
        self.assertEqual(envelope(469,454),((469,0),(454,0))*3)
        self.assertLess(a.position((680000,1),0),a.position((659001,0),0))
        with self.assertRaises((AssertionError,KeyError)):
            envelope(91,1)

    def test_interpreter(self):
        bounds={j:blc.parse(g) for j,b,g,*_ in r.read(p.SRC/'bounds.csv')}
        self.assertEqual(lift36.extract(bounds['G226']),'(n^(n^n))')
        self.assertEqual(lift36.extract(bounds['G244']),'(n^(n^n))')
        self.assertEqual(lift36.branches(bounds['G28'],'G28'),(('(n^(n*n))','n'),'cycle'))
        self.assertIsNone(lift36.extract(bounds['C47']))
        # Repeating a doubled frozen power x-1 times from x^x costs 2x-1.
        e=p.old.parse(lift36.extract(bounds['G63']))
        self.assertEqual(fb.compile_race(e),fb.compile_race(fb.reference(2135,p.BR)))
        self.assertNotEqual(fb.compile_race(e),fb.compile_race(p.old.parse(lift36.extract(bounds['G38']))))

    def test_replay(self):
        q=p.Placement().solve()
        rows=list(r.read(a.OUT/'resolutions.csv'))
        rest=list(r.read(a.OUT/'frontier.csv'))
        self.assertEqual((len(rows),len(rest)),(2431,131))
        self.assertEqual(Counter(x[0] for x in rows+rest),Counter(x[0] for x in p.FR))
        self.assertEqual({b for b,*_ in rest},
                         {b for b,*_ in p.FR if b not in q.keys or any(k not in q.rank for k in q.keys[b])})
        self.assertEqual(q.labels,{int(j):v for j,v in r.read(a.OUT/'branches.csv')})
        self.assertEqual([list(map(str,e)) for e in q.edges],list(r.read(a.OUT/'edges.csv')))
        laws={j:v for j,_,_,_,_,_,_,v,*_ in r.read(a.OUT/'laws.csv')}
        for b,d,j,i,mode,method,keys,expr in rows:
            ranks=tuple(q.rank[x] for x in q.keys[b])
            self.assertEqual(ranks,tuple(map(int,keys.split())))
            self.assertEqual(mode,q.proof.get(b,d))
            if max(ranks)>=9*p.SCALE:
                self.assertEqual(' '.join(map(r.code,r.period(a.record(ranks)))),laws[i])
        for b,j,ks,k,peak in r.read(a.OUT/'exceptions.csv'):
            if not j:
                self.assertEqual(r.prefix((b,0))[2],tuple(map(int,ks.split())))
                self.assertEqual((k,peak),('0','1'))

    def test_inventory(self):
        remap=dict(r.read(a.OUT/'remap.csv'))
        actual=r.read(a.OUT/'members.csv.gz')
        counts=Counter()
        for b,i in r.read(r.OUT/'members.csv.gz'):
            c,j=next(actual)
            if c!=b or j!=remap[i]:
                self.fail(b)
            counts[j,len(b)<=35]+=1
        for (b,i),(c,d,x,j,*_) in zip(actual,r.read(a.OUT/'resolutions.csv'),strict=True):
            self.assertEqual((c,j),(b,i))
            counts[i,False]+=1
        self.assertEqual(counts.total(),2946927)
        keys={}
        for j,s,l,x,y,short,prev,v,w,f,c,t in r.read(a.OUT/'laws.csv'):
            self.assertEqual((counts[j,True],counts[j,False]),(int(x),int(y)))
            self.assertEqual(sum(map(int,(w,f,c,t))),3204)
            vs=[tuple(map(int,z.split('@-'))) if '@' in z else (int(z),0) for z in v.split()]
            keys[j]=a.vector(tuple(vs)*(6//len(vs)))
        self.assertEqual(len(set(keys.values())),3205)
        masks={(i,j):m for i,j,m in r.read(a.OUT/'incomparable.csv')}
        self.assertEqual(masks['94','97'],'BAAAAA')
        for (i,j),mask in masks.items():
            self.assertEqual(mask,''.join('A' if x>y else 'B' if y>x else '='
                                          for x,y in zip(keys[i],keys[j])))
        for i,j,m in r.read(r.OUT/'incomparable.csv'):
            self.assertEqual(masks[remap[i],remap[j]],m)
