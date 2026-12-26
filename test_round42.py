"""Independent checks for the third strict pass."""
from collections import Counter
import csv
from pathlib import Path
import unittest

import blc
import census42_round3 as c
from arithmetic import I,K,Z,D,it
from atlas import numeral
from negative42 import observe
from probe_round42 import A,N,ONE,EXPAND,Machine,Outside
from stack_round42 import staircase
from tier35 import simplify


class Round(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with Path('results/strict42-round3.csv').open() as f:
            cls.saved = list(csv.DictReader(f))
        cls.terms = {int(r['row']):blc.parse(r['program']) for r in cls.saved if r['bits']=='42'}

    def test_round(self):
        for bits,counts in ((42,(24,2,68)),(43,(12,0,527)),(44,(63,0,1249))):
            totals,rows = c.audit(bits)
            self.assertEqual(Counter(r[5] for r in rows),Counter(dict(zip(('yes','no','open'),counts))))
            self.assertEqual(totals['open'],counts[2])
            self.assertEqual([list(map(str,r)) for r in rows],
                             [list(r.values()) for r in self.saved if int(r['bits'])==bits])

    def test_lookup(self):
        for row in (38,56,64,113,114,272,375):
            t = self.terms[row]
            found = c.lookup(blc.encode(t))
            expected = c.decide(t)
            self.assertEqual(found[1],expected[0])
            if found[1]!='open':
                self.assertEqual(found[2:],expected[2:4])

    def test_observations(self):
        for r in self.saved:
            if r['strict']!='yes':
                continue
            t = blc.parse(r['program'])
            for n in range(7):
                self.assertNotIsInstance(observe(t,n,4096),str,(r,n))
        for row in (64,113):
            self.assertEqual([observe(self.terms[row],n) for n in range(2)],
                             [0,1] if row==64 else [0,0])

    def test_independent_overlap(self):
        for file in ('strict42.csv','strict42-next.csv'):
            for r in c.previous.archive.rows(file):
                if r['strict']!='open':
                    self.assertIn(c.decide(blc.parse(r['program']))[0],('open',r['strict']),r)

    def test_machine(self):
        self.assertEqual(ONE,numeral(1))
        self.assertEqual(EXPAND,blc.parse('0000000101111011010'))
        self.assertEqual(Machine().run((EXPAND,N)),N)
        self.assertEqual(Machine().run((ONE,I)),I)
        self.assertEqual(Machine({I:I}).run((A,I)),I)
        with self.assertRaises(Outside):
            Machine({I:I}).run((A,N))
        with self.assertRaises(Outside):
            Machine().result(I)
        with self.assertRaises(Outside):
            Machine(limit=20).result((D,D))
        self.assertIsNone(c.probe_round42.prove((I,)))
        self.assertFalse(c.probe_round42.wrapped((I,)))

    def test_witnesses(self):
        self.assertEqual(c.decide(self.terms[64])[:4],('no','escape42','demanded-power',3))
        self.assertEqual(c.decide(self.terms[113])[:4],('no','stack_round42','stack-period',5))
        self.assertEqual(c.decide(self.terms[114])[0],'yes')
        _,u,z = c.escape42.factor(simplify(self.terms[64])[0])
        self.assertIsNone(c.escape42.prove((it((u,),I),)))
        self.assertIsNone(c.escape42.prove((it(I,z),)))
        # Every bound variable must agree with the schema.
        self.assertIsNone(c.escape42.prove((it((u,),((1,((0,1),(2,))),)),)))
        self.assertIsNone(c.stack_round42.prove((it(((((0,0),K),I),),0),)))

    def test_staircase(self):
        core = ((1,(1,)),0)
        self.assertEqual(staircase(((core,Z),),I,(0,)),'staircase')
        self.assertIsNone(staircase((((core,Z),Z),),I,(0,)))
        self.assertEqual(staircase((((core,Z),Z),),I,(0,0)),'staircase')
