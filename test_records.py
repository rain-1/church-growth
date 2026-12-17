import unittest
from collections import Counter
import gzip
import csv

from records import BASE, OUT, read, prefix, inputs, comparison, envelope, score, BOUND


class TestRecords(unittest.TestCase):
    def test_prefix(self):
        counts = Counter()
        for b,j,ks,k,peak in read(OUT/'exceptions.csv'):
            self.assertEqual(prefix((b,int(j)))[2],tuple(map(int,ks.split())))
            self.assertEqual(max(map(int,ks.split())),int(peak))
            self.assertGreater(int(peak),int(k))
            counts[len(b)<=35]+=1
        self.assertEqual(counts,{True:295,False:127})

    def test_members(self):
        remap = dict(read(OUT/'remap.csv'))
        overrides = {b:str(BOUND[int(p)]) for b,j,x,k,p in read(OUT/'exceptions.csv')}
        actual = Counter()
        with gzip.open(OUT/'members.csv.gz','rt') as src:
            rows=csv.reader(src)
            next(rows)
            for (b,j),(a,i) in zip(inputs(),rows,strict=True):
                self.assertEqual(b,a)
                self.assertEqual(i,remap[overrides.pop(b,str(j))])
                actual[i,len(b)<=35]+=1
        self.assertFalse(overrides)
        self.assertEqual(actual.total(),2944496)
        for i,s,l,n,m,*_ in read(OUT/'laws.csv'):
            self.assertEqual(actual[i,True],int(n))
            self.assertEqual(actual[i,False],int(m))

    def test_examples(self):
        self.assertEqual(envelope((9,1)),envelope((9,2)))
        even,odd = envelope((9,1)),envelope((1,9))
        self.assertNotEqual(even,odd)
        self.assertEqual(score(even),score(odd))
        self.assertEqual(envelope((9,2055)),((2055,1),(2055,0))*3)
        self.assertEqual(envelope((491,9)),((491,0),(491,1))*3)
        self.assertEqual(envelope((491,460)),((491,0),(460,0))*3)
        self.assertEqual(envelope((68,9,38)),((68,0),(68,1),(68,2))*2)

    def test_order(self):
        remap = dict(read(OUT/'remap.csv'))
        vectors = {}
        for j,_,_,_,_,r,_ in read(BASE/'laws.csv'):
            v = envelope(tuple(map(int,r.split())))
            self.assertEqual(v,vectors.setdefault(remap[j],v))
        self.assertEqual(len(vectors),2225)
        pairs = {(a,b):mask for a,b,mask in read(OUT/'incomparable.csv')}
        self.assertEqual(pairs['2052','2056'],'ABABAB')
        self.assertEqual(len(pairs),132)
        self.assertEqual(sum('A' in m and 'B' in m for m in pairs.values()),106)
        last = ()
        keys = {i:comparison(v) for i,v in vectors.items()}
        level = 0
        totals = Counter()
        for i,s,l,_,_,_,_,terms,wins,losses,flips,ties in read(OUT/'laws.csv'):
            v = vectors[i]
            q = score(v)
            self.assertGreaterEqual(q,last)
            level+=int(q!=last)
            last=q
            self.assertEqual(level,int(s))
            parsed = tuple(tuple(map(int,t.split('@-'))) if '@' in t else (int(t),0)
                           for t in terms.split())
            self.assertEqual(v,parsed*(6//len(parsed)))
            for j in range(1,int(i)):
                a,b = keys[str(j)],keys[i]
                if (str(j),i) in pairs:
                    self.assertEqual(pairs.pop((str(j),i)), ''.join(
                        'A' if x>y else 'B' if x<y else '=' for x,y in zip(a,b)))
                elif not all(x<y for x,y in zip(a,b)):
                    self.fail((j,i))
            self.assertEqual(sum(map(int,(wins,losses,flips,ties))),2224)
            totals['wins']+=int(wins)
        self.assertEqual(level,2219)
        self.assertEqual(totals['wins'],2474068)
        self.assertFalse(pairs)
