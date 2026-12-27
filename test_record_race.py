import csv
import unittest
from collections import Counter
from unittest.mock import patch

from ait_replay import output
import blc
from blocks_bound import named
import landmarks
import record_bound as bound
import record_extra as extra
import record_race as race
from symbolic import D, I
import word_bound


def case(i):
    rows = (r for r in race.read(race.ROOT/'race41.csv') if r['bits']=='42')
    return blc.parse(next(r['program'] for j,r in enumerate(rows,1) if j==i))


class Rules(unittest.TestCase):
    def test_histories(self):
        for i in (319,322):
            self.assertEqual(bound.history(case(i)), 'compose-append')
        self.assertEqual(bound.history(case(331)), 'skip-prefix')
        for i in (321,323,332):
            self.assertIsNone(bound.history(case(i)))
        self.assertIsNone(bound.history(named(r'\n.n (\a\b.a (\c\d.b) a) n')))
        self.assertEqual(bound.history(named(r'\n.n (\a\b.a (\c.b (c a a) a)) n n')),
                         'compose-append')

    def test_probing(self):
        f = case(335)
        self.assertIsNone(bound.sct(f))
        self.assertEqual(bound.sct(f, 1), 'sct-1-2-2-2-53')
        for i in (61,96,350,396):
            self.assertEqual(bound.classify(case(i)), 'marked-map')
        self.assertFalse(word_bound.conditional(f, budget=0))

    def test_controls(self):
        for t in [(D,D), *list(landmarks.examples())[2:]]:
            self.assertIsNone(bound.classify(t))
            self.assertIsNone(extra.prove(t))
        self.assertIsNone(bound.sct((D,D)))
        self.assertEqual(race.special(race.R,'arrow')[0], 'reference')
        with self.assertRaises(ValueError):
            race.index([{'b':1},{'b':1}], 'b')
        future = dict(strict='yes', method='unreviewed', rule='new-proof')
        self.assertEqual(race.compare(race.R,'open','',future)[0], 'pending')
        # A known method name is insufficient when the proof fails on the source.
        with self.assertRaises(ValueError):
            race.compare(blc.encode(case(321)), 'open', '',
                         dict(strict='yes', method='record_extra', rule='erased-copy'))

    def test_negative(self):
        for i, why, n in [(76,'coupled-builder-4',4), (183,'growing-power-2',2),
                          (285,'triple-loop-4',4)]:
            self.assertEqual(extra.prove(case(i)), ('no',why,n))
        with patch('record_negative.coupled', return_value=False):
            self.assertIsNone(extra.prove(case(76)))

    def test_positive(self):
        for i, why in [(335,'append-power'), (347,'erased-copy')]:
            t = case(i)
            self.assertEqual(extra.prove(t), ('yes',why))
            self.assertEqual([output(t,n) for n in (0,1)], [0,1])
        self.assertTrue(extra.append_power(named(r'\m.m (\x.x (\a\b.a (b m (m m)))) m m m')))
        self.assertFalse(extra.append_power(named(r'\m.m (\x.x (\a\b.a (b a))) m m m')))
        self.assertFalse(extra.append_power(named(r'\m.m (\x.x (\a\b.a (b m))) m m')))
        self.assertIsNone(extra.prove((I,)))
        # G with arbitrary clocks, including odd and even steps, seed C_2.
        from atlas import numeral
        for j in range(1,6):
            t = (extra.L, ((numeral(j), extra.G), numeral(2)))
            self.assertEqual(output(t), 4**4)

    def test_lookup(self):
        for i, answer in [(76,'no'), (335,'yes'), (347,'yes'), (319,'open')]:
            self.assertEqual(race.lookup(blc.encode(case(i)))[1], answer)


class Archive(unittest.TestCase):
    def test_audit(self):
        expected = {
            41: dict(below=26386936, excluded=215835777, reference=1),
            42: dict(below=48788838, excluded=403785619, pending=11),
        }
        with (race.ROOT/'record-race.csv').open() as stream:
            rows = csv.reader(stream)
            self.assertEqual(next(rows),race.FIELDS)
            for bits in (41,42):
                groups,totals,detail = race.audit(bits)
                self.assertEqual(totals,expected[bits])
                self.assertEqual(groups.total()+sum(r[5]=='yes' for r in detail),
                                 {41:26386937,42:48788821}[bits])
                for row in detail:
                    self.assertEqual(next(rows), list(map(str,row)))
                if bits==42:
                    self.assertEqual([r[4] for r in detail if r[-2]=='pending'],
                                     [56,140,177,321,323,332,338,342,345,349,352])
                    self.assertEqual(Counter(r[7] for r in detail if r[5]=='open'),
                                     {'pending':11,'below':17})
                    pending = [list(map(str,r)) for r in detail if r[-2]=='pending']
                    with (race.ROOT/'record-pending.csv').open() as small:
                        self.assertEqual(list(csv.reader(small)), [race.FIELDS,*pending])
            self.assertIsNone(next(rows,None))

    def test_transfer(self):
        with (race.ROOT/'record-transfer.csv').open() as stream:
            rows = csv.reader(stream)
            self.assertEqual(next(rows),'bits rank program strict bound'.split())
            found = Counter()
            for row in race.transfer():
                self.assertEqual(next(rows),list(map(str,row)))
                found[row[0],bool(row[-1])]+=1
            self.assertIsNone(next(rows,None))
            self.assertEqual(found,{(43,True):237,(43,False):194,
                                    (44,True):521,(44,False):479})


if __name__ == '__main__':
    unittest.main()
