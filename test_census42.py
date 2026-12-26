from collections import Counter
import csv
from pathlib import Path
import unittest
from unittest.mock import patch

import blc
import census42 as c


class Frontier(unittest.TestCase):
    def test_conflict(self):
        with patch.object(c.positive42,'prove',return_value=('yes','positive')), \
             patch.object(c.negative42,'prove',return_value=('no','negative',2)):
            with self.assertRaises(ValueError):
                c.decide((0,))

    def test_overlay(self):
        with Path('results/strict42.csv').open() as f:
            reader=csv.reader(f)
            self.assertEqual(next(reader),c.FIELDS)
            saved=list(reader)
        self.assertEqual(len(saved),len({r[3] for r in saved}))
        self.assertEqual(Counter((r[0],r[5]) for r in saved), {
            ('42','yes'):166,('42','no'):14,('42','open'):214,
            ('43','yes'):289,('43','no'):5,('43','open'):623,
            ('44','yes'):637,('44','no'):24,('44','open'):1503})
        for row in saved:
            self.assertEqual(row[8].isdigit(),row[5]=='no')
            self.assertEqual(bool(row[7]),row[5]!='open')
        counts,ledger=c.audit()
        self.assertEqual(counts,{'yes':48788663,'no':403785591,'open':214})
        self.assertEqual([list(map(str,r)) for r in ledger],saved[:394])
        for r in [ledger[0],ledger[1],next(x for x in ledger if x[7]=='triple-return')]:
            self.assertEqual(c.lookup(r[3])[:2],(r[2],r[5]))

    def test_inheritance(self):
        transfers=c.previous.rows('strict41-transfer.csv')
        b=next(r['program'] for r in transfers if r['bits']=='42')
        self.assertEqual(c.lookup(b)[1:3],('yes','marked-height'))
        self.assertEqual(c.lookup(blc.encode(blc.parse(b))),c.lookup(b))

    def test_graph_prefix(self):
        counts=Counter()
        for r in c.previous.rows('strict42.csv'):
            if r['bits']=='42' and r['strict']=='yes':
                for n in range(5):
                    val=c.negative42.observe(blc.parse(r['program']),n,budget=4096)
                    self.assertNotIsInstance(val,str,(r,n,val))
                    counts[val is not None]+=1
        self.assertEqual(counts[True]+counts[False],830)
        self.assertGreaterEqual(counts[True],450)


if __name__=='__main__':
    unittest.main()
