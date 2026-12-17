"""Independent checks of the closing edition. Run on goblin."""
import unittest
from collections import Counter
import arithmetic as ar
import cert36 as c
import final36 as f
import records36 as a
import records as r
import blc
import depth36


class Final(unittest.TestCase):
    def test_replay(self):
        p=f.Ledger().solve()
        self.assertEqual([list(map(str,edge)) for edge in c.verify(p)],
                         list(r.read(f.OUT/'certificates.csv')))
        self.assertEqual(p.labels,{int(k):v for k,v in r.read(f.OUT/'branches.csv')})
        self.assertEqual(len(set(p.laws.values())|set(dict(f.old_laws()).values())),3301)
        self.assertEqual(list(r.read(f.OUT/'frontier.csv')),[])
        laws={j:v for j,*_,v,w,l,x,y in r.read(f.OUT/'laws.csv')}
        for i,b,kind,j,record,method,keys,proof,expr in r.read(f.OUT/'resolutions.csv'):
            v=p.laws[int(i)]
            self.assertEqual(laws[record],' '.join(map(r.code,r.period(v))))
            self.assertEqual([b,kind,j,expr],p.inputs[int(i)])
        self.assertEqual(p.laws[77],p.laws[92])
        self.assertEqual(p.laws[104],p.laws[126])
        self.assertEqual(p.laws[125][1],(2052*f.S+3,0))
        self.assertEqual(p.laws[125][0],(2052*f.S+3,1))

    def test_previous(self):
        # All old phase orders embed, including every tie. This checks
        # every pair without traversing the whole Cartesian product.
        old=list(f.old_laws())
        for n in range(6):
            pairs=set()
            for _,v in old:
                k,d=v[n]
                pairs.add((a.position((k//100,d),n),f.position(v[n],n)))
            data=sorted(pairs)
            for (x,y),(u,v) in zip(data,data[1:]):
                self.assertLess(x,u)
                self.assertLess(y,v)
        ids=dict(r.read(f.OUT/'remap.csv'))
        previous={(ids[i],ids[j]):m for i,j,m in r.read(a.OUT/'incomparable.csv')}
        oldids=set(ids.values())
        current={(i,j):m for i,j,m in r.read(f.OUT/'incomparable.csv')
                 if i in oldids and j in oldids}
        self.assertEqual(previous,current)

    def test_members(self):
        seen=set()
        counts=Counter()
        for b,j in r.read(f.OUT/'members.csv.gz'):
            key=int('1'+b,2)
            self.assertNotIn(key,seen)
            seen.add(key)
            counts[j,len(b)==36]+=1
        self.assertEqual(len(seen),2947058)
        for j,_,_,u,v,*_ in r.read(f.OUT/'laws.csv'):
            self.assertEqual((counts[j,False],counts[j,True]),(int(u),int(v)))
        for path in (r.BASE/'members.csv.gz',r.DATA[1][0]):
            for b,*_ in r.read(path):
                seen.remove(int('1'+b,2))
        self.assertFalse(seen)

    def test_reader(self):
        import base64
        import gzip
        import json
        html=(f.OUT/'index.html').read_text()
        data=html.split("atob('")[1].split("')")[0]
        rows,front,peaks=json.loads(gzip.decompress(base64.b64decode(data)))
        self.assertFalse(front)
        self.assertEqual(len(peaks),426)
        self.assertNotIn('{{',html)
        checks=set()
        for j,_,_,u,v,_,_,tokens,*_ in r.read(f.OUT/'laws.csv'):
            item=rows[int(j)]
            self.assertEqual(len(item['codes']),int(u)+int(v))
            terms=[s.partition('@-') for s in tokens.split()]
            for n,number in enumerate(item['keys']):
                k,_,a=terms[n%len(terms)]
                self.assertLess(number,2**53)
                checks.add((f.position((int(k),int(a or 0)),n),number))
        self.assertEqual(len(set(y for x,y in checks)),len(checks))
        self.assertEqual([y for x,y in sorted(checks)],sorted(y for x,y in checks))
        for i,j,w in r.read(f.OUT/'incomparable.csv'):
            self.assertEqual(w,''.join('A' if x>y else 'B' if y>x else '='
                for x,y in zip(rows[int(i)]['keys'],rows[int(j)]['keys'])))

    def test_schema(self):
        V=((0,(((0,1),0),)),)
        for k,expr in [(ar.M,'n'),(ar.P,'(n^n)'),((ar.M,ar.P),'((n^n)^n)')]:
            for seed,d in [(ar.M,2),(ar.KM,4)]:
                term=((ar.it(V,seed,k),ar.P),)
                self.assertEqual(c.multiplicity(term),f'g[2*{expr}-{d}](n)')
        self.assertIsNone(c.multiplicity(((ar.it(V,ar.I),ar.M),)))
        self.assertIsNone(c.counter(((ar.it(((0,0),),ar.D),ar.KM),)))
        for i in [77,92]:
            self.assertTrue(depth36.reversal(blc.parse(f.rows()[i][0])))

    def test_words(self):
        self.assertEqual(c.layer_compare("hBh","hhB"),-1)
        self.assertEqual(c.layer_compare("hhB","Fhh"),-1)
        self.assertEqual(c.layer_compare("hhhB","Fhh"),1)
        self.assertIsNone(c.layer_compare("hBB","Fhh"))

    def test_lists(self):
        for power in range(1,12):
            step=((0,1),)
            for _ in range(power):
                step=(0,step)
            term=((ar.it((step,),ar.KM),ar.M),)
            self.assertEqual(c.lists(term),c.ListLaw(power,False,1,"n",1,"M"))
        self.assertIsNone(c.lists(((ar.it(ar.D,ar.KM),ar.M),)))

    def test_conjugacy(self):
        # Exact arithmetic, including the unusually close seed 2.
        for y in range(2,10):
            self.assertEqual((y**(y*y))**2,(y*y)**(y*y))
        self.assertEqual(2**(2**2),16)

    def test_shifts(self):
        p=f.Ledger().solve()
        older=lambda i,j,n:f.position(p.laws[i][n],n)<f.position(p.laws[j][n],n)
        self.assertTrue(older(105,104,0))
        self.assertTrue(older(108,79,0))
        self.assertTrue(older(79,108,1))
        for i in (104,105,108,125,126):
            self.assertEqual(r.period(p.laws[i])[0][1],1)


if __name__=='__main__':
    unittest.main()
