"""Rebuild the fourth pass and cross-check its sufficient tests."""
from collections import Counter
import csv
from pathlib import Path
import unittest

import blc
from arithmetic import I,K,Z,M,R,it
from atlas import numeral
import census42_round4 as c
from negative42 import observe
from reversal_table import pack
from symbolic import D
from tier35 import simplify


class RoundFour(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with Path('results/strict42-round4.csv').open() as stream:
            reader=csv.DictReader(stream)
            if reader.fieldnames!=c.FIELDS:
                raise ValueError(reader.fieldnames)
            cls.saved=list(reader)
        cls.terms={(int(r['bits']),int(r['row'])):blc.parse(r['program']) for r in cls.saved}

    def test_round(self):
        self.assertEqual(len(self.terms),1844)
        for bits in (42,43,44):
            totals,rows=c.audit(bits)
            saved=[list(r.values()) for r in self.saved if int(r['bits'])==bits]
            self.assertEqual([list(map(str,r)) for r in rows],saved)
            if bits==42:
                self.assertEqual(Counter(r[5] for r in rows),{'yes':21,'no':1,'open':46})
                self.assertEqual(totals,{'yes':48788809,'no':403785613,'open':46})

    def test_lookup(self):
        for i in (38,85,99,103,145,314,316,329,336,382):
            t=self.terms[42,i]
            r=c.lookup(blc.encode(t))
            a=c.decide(t)
            self.assertEqual(r[1],a[0])
            if r[1]!='open':
                self.assertEqual(r[2:],a[2:4])

    def test_earlier(self):
        for file in ('strict42.csv','strict42-next.csv','strict42-round3.csv'):
            for r in c.base.archive.rows(file):
                if r['strict']!='open':
                    a=c.decide(blc.parse(r['program']))
                    self.assertIn(a[0],('open',r['strict']),r)

    def test_witnesses(self):
        for r in self.saved:
            t=blc.parse(r['program'])
            if r['strict']=='yes':
                for i in range(7):
                    self.assertNotIsInstance(observe(t,i,4096),str,(r,i))
            if r['strict']=='no':
                i=int(r['input'])
                self.assertNotIsInstance(observe(t,i,4096),int,(r,i))
                self.assertNotEqual(c.residue42.check(simplify(t),i,30000,60),'numeral',r)

    def test_packed(self):
        for modulus in (12,60):
            m=c.residue42.Machine(modulus=modulus)
            try:
                for i in range(1,2*modulus+5):
                    for j in range(1,2*modulus+5):
                        self.assertEqual(m.pack(i**j),m.pack(m.pack(i)**m.pack(j)))
                        self.assertEqual(m.pack(i*j),m.pack(m.pack(i)*m.pack(j)))
            finally:
                m.close()
        check=c.residue42.check
        # A numeral carries both binders, even when its application
        # behaves like identity on lambda-headed terms.
        for n in range(2,7):
            self.assertEqual(check((I,),n),'short')
            self.assertEqual(check((numeral(1),),n),'numeral')
            self.assertEqual(check((Z,),n),'numeral')
            self.assertEqual(check((K,),n),'shape')
            extra_operand=(((1,0),0),)
            self.assertEqual(check(((extra_operand,),),n),'shape')
            self.assertIsNone(check((D,D),n,budget=24))
        self.assertEqual(check(I,2,budget=1),None)

    def test_domain_gaps(self):
        for bits,row,first in [(43,367,7),(43,581,8),(44,1059,7),(44,1459,7),
                               (44,1572,8),(44,1617,8),(44,1777,7)]:
            t=self.terms[bits,row]
            self.assertEqual([observe(t,n,4096) for n in (0,1)],[0,1])
            for n in range(2,first+2):
                result=c.residue42.check(t,n,30000,60)
                self.assertIsNotNone(result)
                self.assertEqual(result=='numeral',n!=first,(bits,row,n))
        t=self.terms[44,1949]
        self.assertEqual(c.residue42.check(t,5,30000,60),'short')

    def test_collapse(self):
        # Direct iteration of the height recurrence before using any quotient.
        for p in range(2,1000):
            j=0
            for _ in range(p):
                if j==2:
                    break
                j=p-1 if not j else max(0,j-3)
            v=(j-1,pack(p)) if j else (0,pack(p**p))
            self.assertEqual(c.collapse42.row_two(pack(p)),v)
        tables=c.collapse42.tables()
        self.assertEqual([max(v[0] for v in table.values()) for table in tables],[9,8,1,0])
        self.assertEqual(c.collapse42.prove(self.terms[42,145])[0],'yes')

    def test_induction_guards(self):
        self.assertEqual(c.descent_round42.interruption(),335)
        self.assertIsNone(c.pairing42.prove(((it(R,M),M),)))
        self.assertIsNone(c.map_round42.prove((D,D)))
        self.assertTrue(c.map_round42.preserves(self.terms[42,356][1]))
        self.assertNotEqual(c.map_round42.class_of((1,)),{0})
        for i in (329,336):
            self.assertEqual(c.constant_round42.prove(self.terms[42,i])[0],'yes')
        self.assertEqual(c.pairing42.prove(self.terms[42,314]),('no','odd-survivor',3))
        self.assertEqual(c.residue42.check(self.terms[42,314],3),'shape')
