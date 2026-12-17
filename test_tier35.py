import csv
import gzip
import unittest
from collections import Counter

import blc
import models35
import numerals
import order35
import power35
import tier35
from tier35 import OUT


class Tier35(unittest.TestCase):
    def test_cutoff(self):
        b='00010101101000011000011000111000110'
        f=blc.parse(b)
        self.assertTrue(all(numerals.concrete(f,n) for n in (0,1,2)))
        for n in range(2,50):
            a=power35.abstract(f,n,8,6)
            if n%6:
                self.assertEqual(a,("N",8+(n-8)%6 if n>=8 else n))
            if not n%6:
                self.assertEqual(a[0],'long')

    def test_resolutions(self):
        counter=Counter()
        for j,b,t,r,k,e in order35.read('resolutions',OUT):
            if j:
                self.assertEqual(tier35.decide(blc.parse(b)),(t,r,int(k),e),j)
                counter[t]+=1
        self.assertEqual(counter,dict(yes=64,no=63))

    def test_models(self):
        data={j:blc.parse(b) for j,b,*_ in order35.read('models',OUT)}
        for j,b,_,kind,step,v in order35.read('models',OUT):
            if kind=='diagonal':
                self.assertEqual(models35.compile_map(data[j]),(step,v.replace(models35.HIGH[step]+'[','h[')))
        for j in (2,58,69,96,97,98,103,104,105,108):
            for n in range(2,7):
                z=power35.abstract(data['M'+str(j)],n,12,6)
                small=n%2 if j in (2,58,103,104,105,108) else n%3==0 if j==69 else n%2==0
                self.assertEqual(z==('N',n),bool(small),(j,n,z))

    def test_census(self):
        outcomes=Counter()
        failures=[]
        counts=Counter()
        with gzip.open(OUT/'members.csv.gz','rt') as f,gzip.open(OUT/'strict.csv.gz','rt') as g:
            rows=csv.reader(f)
            next(rows)
            for _ in range(911794):
                b,j=next(rows)
                counts[j]+=1
            strict=csv.reader(g)
            next(strict)
            for b,t,r,k in strict:
                outcomes[t]+=1
                if t=='yes':
                    a,j=next(rows)
                    self.assertEqual(a,b)
                    counts[j]+=1
                elif int(k)>=6:
                    failures.append((b,k))
            self.assertIsNone(next(rows,None))
        self.assertEqual(outcomes,dict(yes=713337,no=5264526))
        self.assertEqual(failures,[('00010101101000011000011000111000110','6')])
        self.assertEqual(counts.pop(''),len(list(order35.read('frontier',OUT))))
        laws=list(order35.read('laws',OUT))
        self.assertEqual(counts,{j:int(n) for j,_,_,n,*_ in laws})
        self.assertEqual(laws[-1][4],'010001101000000101010110101101010')
        self.assertEqual(laws[-4][4],'00010101011010000001011011011101010')
