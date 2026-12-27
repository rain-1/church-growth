"""Regression checks for the two different quantifiers in report 283."""
from collections import Counter
import csv
import unittest

import blc
from blocks_bound import named
import partial33 as race
import partial_reset
import reject33
import small_partial
import rivals33
import word_budget33 as words


def rows(name):
    with (race.OUT / name).open() as src:
        return list(csv.DictReader(src))


class Partial33(unittest.TestCase):
    def test_domain_supplement(self):
        ledger = rows('../partial32.csv')
        self.assertEqual(len({r['program'] for r in ledger}), 697)
        self.assertEqual(Counter(r['reason'] for r in ledger), {'bounded': 669, 'total': 28})
        self.assertEqual(Counter(r['old_domain'] for r in ledger), {'cofinite': 12, 'open': 685})
        for row in ledger:
            self.assertEqual(small_partial.display(blc.parse(row['program'])), row['term'])

    def test_ledger(self):
        for n, unresolved, excluded in ((30, 975, 3), (31, 1559, 7),
                                        (32, 3673, 25), (33, 5605, 83)):
            screen = rows(f'screen{n}.csv')
            counts = {r['method']: int(r['count']) for r in rows(f'counts{n}.csv')}
            self.assertEqual(sum(counts.values()), blc.count('bits', n))
            self.assertEqual(counts['open'], unresolved)
            self.assertEqual(len({r['program'] for r in screen}), unresolved)
            proof = rows(f'proofs{n}.csv')
            self.assertEqual(len(proof), unresolved)
            self.assertEqual([r['program'] for r in screen], [r['program'] for r in proof])
            self.assertEqual(sum(r['verdict'] == 'nontotal' for r in proof), excluded)
            for row in proof:
                bits = row['program']
                self.assertEqual(len(bits), n)
                self.assertIn(row['verdict'], ('below', 'nontotal', 'reset'))
                self.assertEqual(row['verdict'] == 'reset', bits == partial_reset.BITS)
                self.assertEqual(row['verdict'] == 'nontotal', '@' in row['rule'])

    def test_finite_lemmas(self):
        sources = {
            r"\m.m (m (\a\b\c.a c b) m)": 'swap',
            r"\m.m D (\a\b.b m a)": 'note-288@4',
            r"\m.m (\a\b.b b a) m (m m)": 'copy',
            r"\m.m (\a\b.a b b) m Z": 'zero',
            r"\m.m (\a\b.b (a a (\c.b))) m": 'rigid',
            r"\m.m (\a\b.a a (b (\c.b))) m": 'guard',
            r"\m.m (\a.a (\b\c\d.b a)) m": 'padding',
            r"\m.m (\a.a (\b\c.c (b a))) m": 'right',
            r"\m.m (\a.a (\b\c.c (a b))) m": 'right',
            r"\m.m (\a.a (\b\c.b c a)) m": 'triple',
            r"\m.m (\a.a (\b\c.c a b)) m": 'packet@4',
            r"\m.m (\a.a (\b.b (b a b))) m": 'demand@2',
            r"\m.m (\a.a (\b.b a (b b))) m": 'demand@2',
            r"\m.m (\a.a (\b.b a b b)) m": 'demand@2',
            r"\m.m (\a\b.b b b a) m m": 'copy',
            r"\m.m m (\a\b.b b a) m m": 'copy',
            r"D (\t\a.t a (\b.b t))": 'append',
            r"D (\t\a.a t (\b.a) t)": 'note-289',
        }
        self.assertEqual({blc.encode(named(s)): v for s, v in sources.items()}, race.SPECIAL)
        for bits, tag in race.SPECIAL.items():
            answer, _ = race.last(blc.parse(bits))
            self.assertEqual(answer, 'nontotal' if '@' in tag else 'below')

    def test_shift(self):
        for body, expected in [('b (c a)', 130), ('a (c b)', 133), ('a c b', 137)]:
            for src in [r"\m.m (\a.a (\b\c.%s)) m", r"\m.(m m) (\a.a (\b\c.%s)) (m (m m))"]:
                t = named(src % body)
                self.assertEqual(race.shift(t), expected)
                self.assertEqual(race.last(t)[0], 'nontotal' if expected == 137 else 'below')
        self.assertIsNone(race.shift(named(r"\m.m (\a.a (\b\c.a c b)) I")))
        self.assertIsNone(race.shift(partial_reset.source(0)))

    def test_negative_search(self):
        for src, expected in [(reject33.THREAD, (6, 28, 3)), (reject33.DOUBLE, (7, 155, 5))]:
            f = blc.parse(src)
            n, cells, loop = reject33.tower_cycle(f)
            self.assertEqual((n, cells, len(loop)-1), expected)
            self.assertEqual(reject33.witness33(f), (n, 'power-cycle'))
        self.assertIsNone(reject33.flow((0,), budget=0))
        self.assertFalse(small_partial.no_word((0,), limit=0))
        self.assertIsNone(reject33.reject33((0,)))
        self.assertIsNone(reject33.witness33((0,)))
        self.assertFalse(small_partial.no_word((0,)))
        self.assertTrue(small_partial.no_word(named(r"\m.I")))

    def test_symbolic_power(self):
        for source in [r"\m.D (\a.m a (\b.a))", r"\m.D (m (\a.a (\b.m a)))",
                       r"\m.m (\a.a (\b.m (b (\c.b)))) m"]:
            self.assertTrue(rivals33.power_trap(named(source)), source)
        # One copy of the plain operator on itself just gives the operator.
        self.assertFalse(rivals33.power_trap(named(r"\m.D (\a.a (\b.a))")))
        for f in [named(r"\m.m"), partial_reset.source(0), named(r"\m.m m m")]:
            self.assertIsNone(rivals33.uniform(f))
            self.assertFalse(rivals33.power_trap(f))
        self.assertFalse(rivals33.power_trap(named(r"\m.m (\a.a (\b.b)) m")))

    def test_rival_ledger(self):
        rivals = rows('rivals.csv')
        omitted = {r['program']: r['rule'] for r in rows('proofs33.csv')
                   if r['verdict'] == 'nontotal'}
        self.assertEqual(len(rivals), len(omitted))
        self.assertEqual({r['program']: r['divergence'] for r in rivals}, omitted)
        self.assertEqual(Counter(r['bound'].split('-')[0] for r in rivals),
                         {'?': 6, 'table': 36, 'power': 22, 'identity': 3,
                          'unused': 1, 'flow': 1, 'swap': 1, 'lemma': 13})
        for row in rivals:
            t = blc.parse(row['program'])
            self.assertEqual(row['term'], small_partial.display(t))
            if row['bound'].startswith(('table-', 'power-', 'identity-')):
                self.assertEqual(rivals33.bound(t), row['bound'])

    def test_budget(self):
        for bits, method in {
            '000101011010000001011101100011010': 'shell',
            '000101100001100001011011010011010': 'right',
            '000101100001100000011100111101010': 'marked',
            '000100011010011000010110000011010': 'feed-loop',
            '000101100001011000011000001101010': 'feed-orbit',
            partial_reset.BITS: None,
            '00010101011000000001010110111011010101010': None,
        }.items():
            f = blc.parse(bits)
            self.assertEqual(words.prove(f), method)
            self.assertIn(words.prove(f, budget=0), (None, 'feed-loop', 'feed-orbit'))
        self.assertEqual(race.prove(partial_reset.source(0)), ('reset', 'note-278'))


if __name__ == '__main__':
    unittest.main()
