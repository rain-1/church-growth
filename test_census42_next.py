"""Independent replays, negative controls and frozen earlier joins."""
from collections import Counter
import csv
from pathlib import Path
import unittest
from unittest.mock import patch

import blc
import census42_next as c
from arithmetic import M, I, K, R, KM, it
from negative42 import observe
from tier35 import simplify


class Applications(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with Path('results/strict42-next.csv').open() as f:
            reader = csv.DictReader(f)
            if reader.fieldnames != c.FIELDS:
                raise ValueError(reader.fieldnames)
            cls.saved = list(reader)
        cls.cases = {int(r['row']): blc.parse(r['program']) for r in cls.saved
                     if r['bits']=='42'}

    def test_conflict(self):
        with patch.object(c.supply42, 'prove', return_value=('yes','positive')), \
             patch.object(c.odd42, 'prove', return_value=('no','negative',3)):
            with self.assertRaises(ValueError):
                c.decide((0,))
        with patch.object(c.odd42, 'prove', return_value=('no','negative',-1)):
            with self.assertRaises(ValueError):
                c.decide((0,))

    def test_ledger(self):
        self.assertEqual(len(self.saved), len(set(r['program'] for r in self.saved)))
        totals = {42:(101,19,94), 43:(79,5,539), 44:(188,3,1312)}
        for bits in totals:
            counts, ledger = c.audit(bits)
            saved = [list(r.values()) for r in self.saved if int(r['bits']) == bits]
            self.assertEqual(saved, [list(map(str, row)) for row in ledger])
            self.assertEqual(Counter(row[5] for row in ledger),
                             dict(zip(('yes','no','open'), totals[bits])))
            if bits == 42:
                self.assertEqual(counts, {'yes':48788764,'no':403785610,'open':94})
                self.assertEqual(c.coverage(ledger)[1]['supply42'],34)
            for row in ledger:
                self.assertEqual(bool(row[-1]), row[5]!='open')
                self.assertEqual(type(row[8]) is int, row[5]=='no')

    def test_lookup(self):
        for i, status in ((20,'yes'),(21,'yes'),(38,'open'),(98,'no'),(311,'no')):
            b = blc.encode(self.cases[i])
            self.assertEqual(c.lookup(b)[:2], (c.archive.ranges.rank(b),status))
        prior = next(r for r in c.archive.rows('strict42.csv')
                     if r['bits']=='42' and r['strict']=='yes')
        self.assertEqual(c.lookup(prior['program']), c.census42.lookup(prior['program']))

    def test_crosscheck(self):
        hits = 0
        for r in c.archive.rows('strict42.csv'):
            if r['strict'] == 'open':
                continue
            answer = c.decide(blc.parse(r['program']))
            if answer[0]!='open':
                self.assertEqual(answer[0],r['strict'],(r,answer))
                hits += 1
        self.assertEqual(hits,111)

    def test_graph(self):
        checks = Counter()
        for r in self.saved:
            if r['strict']=='open':
                continue
            yes = r['strict']=='yes'
            for n in range(5) if yes else [int(r['input'])]:
                value = observe(blc.parse(r['program']), n, 4096)
                if value is not None:
                    self.assertEqual(type(value) is int, yes, (r,n,value))
                    checks[int(r['bits']),yes] += 1
        for bits, n in [(42,381),(43,275),(44,667)]:
            self.assertGreaterEqual(checks[bits,True],n)

    def test_correlated(self):
        m = c.correlated42
        for i, rows in zip([20,21,263,264,268],[330,333,324,331,334]):
            tree = m.compile_term(simplify(self.cases[i])[0])
            self.assertEqual(m.certificate(tree),(rows,i==21))
        tree = m.compile_term(simplify(self.cases[21])[0])
        ev = m.Evaluator(32,'n')
        try:
            self.assertEqual(ev.run(tree[1]),{((30,),16),(0,16)})
            self.assertEqual(ev.run(tree),{(0,16)})
            # Mixing different branches gives a spurious nonnumerical result.
            self.assertEqual(ev.apply((0,16),((30,),16)),{((30,),16)})
            ev.c.verify()
        finally:
            ev.c.clear()
        with self.assertRaises(m.Outside):
            m.certificate(('call',('tower','n'),('tower','square')))
        self.assertIsNone(m.prove((it(R,M),)))

    def test_supply(self):
        m = c.supply42
        for i in [35,40,41,42,43,65,66,67,77,84,120,129,153,202,203,212,230,271,286]:
            self.assertEqual(m.prove(self.cases[i])[0],'yes')
        # A stack rooted in I requires a spare numerical operand.
        self.assertFalse(m.enough(0,0,False,[M],[]))
        self.assertFalse(m.enough(1,0,False,[M],[I]))
        self.assertTrue(m.enough(1,0,False,[I],[M]))
        self.assertIsNone(m.spend(it(((0,1),),it(R,M,(M,M)))))
        self.assertIsNone(m.opening(1))  # returning the unevaluated previous map
        self.assertIsNone(m.opening((1,((1,0),))))

    def test_odd(self):
        m = c.odd42
        for i in [160,164,165,239,243,244,295,300,301,302,303,337,343]:
            self.assertEqual(m.prove(self.cases[i]),('no','odd-height',3))
        for i in [37,267]:
            self.assertEqual(m.prove(self.cases[i]),('yes','paired-self-power'))
        step = (((0,R),0),)
        self.assertEqual(m.restart(it(step,M)),('no','unpaired-self-power',3))
        self.assertEqual(m.height((it(R,M),it(R,M))),0)
        with self.assertRaises(m.Outside):
            m.height((((it(R,M),M),M),M))
        self.assertFalse(m.growth((1,((1,0),))))

    def test_columns(self):
        m = c.columns42
        for i in [59,69,70,95,111,205,207,298]:
            self.assertEqual(m.prove(self.cases[i])[0],'yes')
        self.assertIsNone(m.live((it(((0,(((0,1),0),)),),KM),I)))
        bad = ((((0,1),0),),)
        self.assertFalse(m.builder((M,bad)))
        self.assertFalse(m.builder((M,K)))


if __name__ == '__main__':
    unittest.main()
