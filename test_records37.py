import base64
from collections import Counter
import gzip
import json
import unittest

import blc
import cert37
import finish34
import heights37
import rally37
import records37 as r
from place37 import FR,OLD,OUT,read


class Atlas(unittest.TestCase):
    def test_members(self):
        old=dict(read(r.OUT/'remap.csv'))
        additions={b:j for _,b,_,_,j,*_ in read(r.OUT/'resolutions.csv')}
        holdouts={b for _,b,*_ in read(r.OUT/'frontier.csv')}
        self.assertFalse(additions.keys() & holdouts)
        self.assertEqual(additions.keys()|holdouts,{b for b,*_ in FR.values()})
        src=iter(read(r.OUT/'members.csv.gz'))
        counts=Counter()
        for path in (OLD/'members.csv.gz',OUT/'growth.csv.gz'):
            for b,j in read(path):
                if not j:continue
                expected=old[j]
                if next(src)!=[b,expected]:self.fail(b)
                counts[expected]+=1
        for b,j in src:
            self.assertEqual(additions.pop(b),j)
            counts[j]+=1
        self.assertFalse(additions)
        self.assertEqual(counts.total()+len(holdouts),5305195)
        for j,_,_,u,v,*_ in read(r.OUT/'laws.csv'):
            self.assertEqual(counts[j],int(u)+int(v))

    def test_page(self):
        html=(r.OUT/'index.html').read_text()
        compressed=html.split("atob('")[1].split("'")[0]
        rows,front,peaks=json.loads(gzip.decompress(base64.b64decode(compressed)))
        self.assertEqual(set(front),{b for _,b,*_ in read(r.OUT/'frontier.csv')})
        self.assertEqual(len(peaks),426+285+3)
        self.assertIn('mod 12',html)
        checks={}
        for j,_,_,u,v,b,_,tokens,*_ in read(r.OUT/'laws.csv'):
            row=rows[int(j)]
            self.assertEqual(len(row['codes']),int(u)+int(v))
            self.assertEqual(len(row['keys']),12)
            terms=[s.partition('@-') for s in tokens.split()]
            for n,rank in enumerate(row['keys']):
                k,_,a=terms[n%len(terms)]
                pos=r.position((int(k),int(a or 0)),n)
                self.assertEqual(checks.setdefault(pos,rank),rank)
        self.assertEqual([checks[k] for k in sorted(checks)],list(range(len(checks))))
        for i,j,mask in read(r.OUT/'incomparable.csv'):
            self.assertEqual(mask,''.join('A' if x>y else 'B' if y>x else '='
                for x,y in zip(rows[int(i)]['keys'],rows[int(j)]['keys'])))

    def test_correction(self):
        remap=dict(read(r.OUT/'remap.csv'))
        order=sorted(map(int,remap),key=lambda j:int(remap[str(j)]))
        expect=list(range(1,3302))
        expect.insert(2142,expect.pop(2144))
        self.assertEqual(order,expect)
        v=dict(r.previous())
        for j in (2143,2144):
            self.assertTrue(all(a<b for a,b in zip(r.vector(v[2145]),r.vector(v[j]))))
        for a in (2143,2144):
            x,y=[cert37.phase(k) for k in (1456*r.S+1,(a-688)*r.S)]
            self.assertEqual(cert37.restart.phase_order(x,y)[0],-1)

    def test_clocks(self):
        a,b=[finish34.parse(f'iter(iter(n,n,x0 -> {g}), n, x0 -> x0^x0)')
             for g in ('n^x0','x0^x0')]
        self.assertEqual(heights37.compare(a,b)[0],-1)
        x,y=[rally37.build(f'iter(n, n, x0 -> iter({k}, x0, x1 -> x1^x1))')
             for k in ('x0*n','x0*x0')]
        self.assertEqual(rally37.compare(x,y)[0],-1)
        self.assertIsNone(cert37.diagonal(blc.parse('0010')))

    def test_period_four(self):
        laws={j:v for j,*_,v,w,l,x,y in read(r.OUT/'laws.csv')}
        cases={c:j for _,_,_,c,j,*_ in read(r.OUT/'resolutions.csv')}
        v=laws[cases['C172']].split()
        self.assertEqual(v,[v[0]]+[v[0]+'@-'+str(d) for d in range(1,4)])
        self.assertEqual(len(set(cases[g] for g in ('G662','G656','G652','G595','G660'))),5)


if __name__=='__main__':
    unittest.main()
