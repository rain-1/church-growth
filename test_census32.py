import csv
from collections import Counter
import unittest

import arithmetic
import atlas
import blc
import bounds
from census32 import OUT, resolve, WIN
import indices
import leaders
import numerals as nu
import tail_flow
from verify32 import programs


class Census32Tests(unittest.TestCase):
    def test_tail_language(self):
        f = blc.parse('00010110000110000110100000000010')
        for k in range(5):
            self.assertIsInstance(atlas.point(f,k), int)
            self.assertFalse(tail_flow.find((f,tail_flow.tail_input(k))))
        self.assertTrue(tail_flow.find((f,tail_flow.tail_input(5))))
        for j in range(6):
            self.assertFalse(tail_flow.find((atlas.I,tail_flow.tail_input(j))))

    def test_late_failure(self):
        b = '00010101011010000110000000101010'
        self.assertEqual(resolve(b)[:6], ('total','','three-cycle','N','three-cycle',5))
        f = blc.parse(b)
        self.assertTrue(all(nu.concrete(f,i) for i in range(5)))
        self.assertEqual(arithmetic.failure(f), (5,'three-cycle'))

    def test_indices(self):
        for b in ['0010','00011010','000101101010','000110011010','000101100001101010']:
            f = blc.parse(b)
            v = indices.extract(f)
            self.assertEqual(atlas.point(f,2),5*indices.evaluate(v,2)+6)
        with self.assertRaises(indices.Unknown):
            indices.extract((atlas.I,))
        self.assertEqual(bounds.bound(indices.extract(blc.parse(WIN))),'winner')

    def test_records(self):
        expected = Counter()
        witnesses = []
        counts = Counter()
        for b,d,a,e,r,k,i in programs():
            expected[len(b)] += 1
            counts[d] += 1
            if a=='yes':
                counts['always'] += 1
                self.assertEqual((d,e),('total','yes'))
            else:
                self.assertEqual(a,'no')
                if int(k)>=5:
                    witnesses.append((r,k))
        self.assertEqual(expected, Counter({j:blc.count('bits',j) for j in range(4,33)}))
        self.assertEqual(counts,dict(total=2141268,finite=6858,cofinite=12,open=685,always=283278))
        self.assertCountEqual(witnesses,[('cutoff','5')]*2+[('three-cycle','5')])

    def test_rank(self):
        with (OUT/'leaders.csv').open() as src:
            rows = [r['program'] for r in csv.DictReader(src)]
        self.assertEqual(rows,leaders.ranked())
        self.assertEqual([len(b) for b in rows],[32]*9+[28])
