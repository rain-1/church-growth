"""Cross-check the automatic inductions and fifth strict overlay."""
import csv
from collections import Counter
from functools import lru_cache
from pathlib import Path
import unittest

import blc
import census42_round5 as c
import colour42
from negative42 import observe
from residue42 import check
from reversal_table import Outside
from tier35 import simplify
import tower_round42 as tower


class RoundFive(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with Path('results/strict42-round5.csv').open() as stream:
            reader=csv.DictReader(stream)
            if reader.fieldnames!=c.FIELDS:raise ValueError(reader.fieldnames)
            cls.saved=list(reader)
        cls.ts={int(r['row']):blc.parse(r['program']) for r in cls.saved if r['bits']=='42'}

    def test_round(self):
        for bits,counts in [(42,(10,3,33)),(43,(6,0,488)),(44,(19,9,1173))]:
            totals,rows=c.audit(bits)
            saved=[list(r.values()) for r in self.saved if int(r['bits'])==bits]
            self.assertEqual([list(map(str,r)) for r in rows],saved)
            self.assertEqual(Counter(x[5] for x in rows),Counter(dict(zip(('yes','no','open'),counts))))
            if bits==42:
                self.assertEqual(totals,{'yes':48788819,'no':403785616,'open':33})

    def test_lookup(self):
        for k in (38,108,124,126,127,128,130,161,200,210,240,266,310,399):
            t=self.ts[k]
            _,status,rule,witness=c.lookup(blc.encode(t))
            a=c.decide(t)
            self.assertEqual(status,a[0])
            if status!='open':self.assertEqual((rule,witness),a[2:4])

    def test_earlier(self):
        for file in ('strict42.csv','strict42-next.csv','strict42-round3.csv','strict42-round4.csv'):
            for r in c.base.archive.rows(file):
                if r['strict']!='open':
                    a=c.decide(blc.parse(r['program']))
                    self.assertIn(a[0],('open',r['strict']),r)

    def test_observations(self):
        for r in self.saved:
            if r['strict']=='open':continue
            t=blc.parse(r['program'])
            if r['strict']=='yes':
                for n in range(7):
                    self.assertNotIsInstance(observe(t,n,4096),str,(r,n))
                    if n>=2:self.assertIn(check(t,n,30000,60),(None,'numeral'),(r,n))
            else:
                n=int(r['input'])
                self.assertNotIsInstance(observe(t,n,4096),int,r)
                self.assertNotEqual(check(t,n,30000,60),'numeral',r)

    def test_wrappers(self):
        p,=tower.programs(self.ts[310])
        for n in range(2,24):
            tower.audit(p,n,1,reject=n%6==1)
        self.assertEqual(c.decide(self.ts[310])[3],7)
        with self.assertRaises(Outside):tower.audit(p,7,1)

    def test_induction(self):
        p,=tower.programs(simplify(self.ts[200]))
        self.assertEqual(tower.certificate(p),132)
        self.assertEqual(p[-1][0],'neighbour')
        with self.assertRaises(Outside):tower.audit(p,12,5)
        # A guessed fixed answer still has to satisfy the equations.
        class Wrong(tower.Table):
            def guess(self,row):
                self.wait.add(row)
                return (0,1,0)
        table=Wrong('B','M',12,1)
        try:
            table.request(table.level((12,)),table.env['M'])
            with self.assertRaises(Outside):table.verify()
        finally:table.close()

    def test_colours(self):
        p,=tower.programs(self.ts[266])
        _,body,seed,_=p
        q=colour42.search(body,seed,4,4)
        self.assertEqual([q.apply((i,False),colour42.K) for i in range(1,5)],
                         [{colour42.N},{colour42.N},{(2,True)},{colour42.N}])
        self.assertEqual(q.power(2,colour42.N),{colour42.N})
        self.assertIsNone(colour42.search(('B','B'),'M',4,4))
        with self.assertRaises(Outside):
            colour42.certify(((0,),body,seed,('M',)))

    def test_restarts(self):
        for k in (126,128):
            self.assertEqual(c.decide(self.ts[k])[3],3)
            self.assertTrue(c.restart42.prefix(self.ts[k]))
        for k in (124,127,130,161,210,240,399):
            self.assertEqual(c.restart42.prove(self.ts[k])[0],'yes')

    def test_argument_powers(self):
        # Direct recursion from Q_i b = b^[p] Q_{i-1}.
        # Keep the multiplicity on the right, including single copies.
        for p in range(2,18):
            @lru_cache(None)
            def one(i,j,k):
                if j==0:return i-1,p
                return repeat(j,i-1,1,p*k)
            def repeat(i,j,k,count):
                for _ in range(count):
                    j,k=one(i,j,k)
                return j,k
            for i in range(1,p):
                for j in range(p):
                    if p%2:
                        expect=0 if j else i-1
                    else:
                        expect=i-1 if j and (j==1 or (i-j)%2) else 0
                    for k in (1,p):
                        for count in (p,p+2):
                            self.assertEqual(repeat(i,j,k,count)[0],expect,(p,i,j,k))
            one.cache_clear()
