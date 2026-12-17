from collections import Counter
import csv
import unittest

import atlas
import blc
import gaps
import numerals as nu
import strata


class NumeralTests(unittest.TestCase):
    def test_no_eta(self):
        self.assertFalse(nu.concrete((atlas.I,), 0))
        self.assertEqual(nu.abstract(atlas.I), nu.BAD)
        for n in range(7):
            t = atlas.numeral(n)
            self.assertTrue(nu.concrete((t,), 0))
            self.assertEqual(nu.abstract(t), nu.P if n else nu.Z)
        self.assertIsNone(nu.concrete((atlas.OMEGA,), 3, fuel=100))

    def test_law_139(self):
        for bits, at_zero, later in [('0010', True, 'yes'),
                                     ('00010110001100010', False, 'yes'),
                                     ('000001110000110110', True, 'no')]:
            f = blc.parse(bits)
            self.assertEqual(strata.profile(f), strata.profile(atlas.I))
            self.assertEqual(nu.concrete(f, 0), at_zero)
            self.assertEqual(nu.eventual(f), later)
            for n in range(1, 10):
                self.assertEqual(nu.concrete(f, n), later == 'yes')

    def test_cofinite(self):
        bits = '0001011000110010001101000011010'
        rows = [[bits, 'mixed'], ['0010', 'total'],
                [blc.encode(gaps.alternating(0)), 'mixed']]
        ps, op = strata.group(rows)
        self.assertEqual(op, [])
        self.assertEqual(dict(ps), {strata.profile(atlas.I): [bits, '0010']})
        self.assertEqual(atlas.point(blc.parse(bits), 0), 'D')
        self.assertEqual(nu.eventual(strata.tail_representative(blc.parse(bits), 'mixed')), 'yes')
        for k in range(4):
            f = atlas.except_at(atlas.numeral(k))
            self.assertIsNotNone(strata.tail_representative(f, 'cofinite'))

    def test_exchange(self):
        for b in ['00010110010110000001101101010', '00010101011000000110110101010']:
            f = blc.parse(b)
            self.assertEqual(nu.strict(f), ('exchange', 3))
            for n in range(3):
                self.assertTrue(nu.concrete(f, n))
        self.assertFalse(nu.triple_exchange(atlas.I))
        three = atlas.numeral(3)
        u = ((three, (((0, 1),),)), three)
        self.assertFalse(nu.triple_exchange((((three, u), atlas.numeral(2)),)))

    def test_ledger(self):
        with open('results/numerals.csv') as src, open('results/atlas.csv') as other:
            counts = Counter()
            for row, orig in zip(csv.DictReader(src), csv.DictReader(other), strict=True):
                b = orig['program']
                self.assertEqual(row['program'], b)
                a, e = row['always'], row['eventually']
                counts[a, e] += 1
                if a == 'yes':
                    self.assertEqual(orig['status'], 'total')
                    for i in range(5):
                        if orig[str(i)].isdigit():
                            self.assertEqual(int(orig[str(i)]) % 5, 1)
                if e == 'open':
                    self.assertGreaterEqual(len(b), 25)
        self.assertEqual(counts, {('yes', 'yes'): 49459, ('no', 'yes'): 21178,
                                  ('no', 'no'): 282671, ('no', 'open'): 315})
