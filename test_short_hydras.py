"""Cross-check the bounded census of reports 375–378."""
import csv
from collections import Counter
from math import comb
from pathlib import Path
import re
import unittest

import blc
from hydra_trade import Direct, capacity, compare
import short_hydras as sh

ROOT = Path(__file__).parent


def read(key):
    with (ROOT / 'results' / f'short-hydras-{key}.csv').open() as f:
        return list(csv.DictReader(f))


def exact(t, n):
    if t == 0:
        return n
    return exact(t[1], n)**exact(t[0], n)


class Short(unittest.TestCase):
    def test_sizes_and_paths(self):
        for d in range(2, 8):
            for c in range(1, 8):
                size = (d*d + 13*d + 16)//2 + (c-1)*(d+4)
                self.assertEqual(len(blc.encode(sh.operator(d, c))), size)
        for m in range(9):
            counts = Counter(sum(side == 'R' for side, _ in p) for p in sh.paths(m))
            for k in range(m+2):
                self.assertEqual(sum(v for i, v in counts.items() if i >= k), comb(2*m, m+k))
        for cap in (2, 3, 4, 17, 256, 65537):
            for size in range(1, 5):
                for t in sh.pure(size):
                    self.assertEqual(sh.capped(t, 2, cap), min(cap, exact(t, 2)))

    def test_formula_independent_of_walk(self):
        expected = {}
        # Sum over the cost polynomial and the binomial tail, without
        # constructing a lambda term or enumerating any application trees.
        for d in range(2, 10):
            for c in range(1, 12):
                size = (d*d + 13*d + 16)//2 + (c-1)*(d+4)
                for n in range(2, 18):
                    for kind, delta, required in [('hydra', 0, d+1), ('feedback', 4*d+10, 1)]:
                        for m in range(int(kind == 'feedback'), 20):
                            cost = 10 + 5*n + size + delta + 4*m
                            if cost > 86:
                                break
                            expected[cost, kind, d, c, n, m] = comb(2*m, m), comb(2*m, m+required)
        ledger = read('count')
        actual = {(int(r['bits']), r['kind'], int(r['d']), int(r['c']), int(r['n']),
                   int(r['leaves'])): (int(r['total']), int(r['numeral'])) for r in ledger}
        self.assertEqual(len(ledger), len(actual))
        self.assertEqual(actual, expected)
        for bits, target in [(83, (313545, 118676, 118674, 2, 0)),
                             (86, (463094, 169489, 169487, 2, 0))]:
            self.assertEqual(tuple(sum(int(r[k]) for r in ledger if int(r['bits']) <= bits)
                                   for k in ['total', 'numeral', 'below', 'equal', 'open']), target)

    def test_literals(self):
        table = read('source')
        self.assertEqual(len(table), 2915)
        self.assertEqual(len({r['blc'] for r in table}), len(table))
        for r in table:
            self.assertEqual(len(r['blc']), int(r['bits']))
            self.assertEqual(blc.encode(blc.parse(r['blc'])), r['blc'])
        lean = (ROOT / 'Church' / 'Flat.lean').read_text()
        self.assertCountEqual(re.findall(r'"([01]{80,})"', lean),
                              [r['blc'] for r in table if r['proof'].startswith('flat-')])
        self.assertFalse(any(r['vs83'] == 'open' for r in table))
        cross = (ROOT / 'Church' / 'Cross.lean').read_text()
        self.assertEqual(re.findall(r'"([01]{86})"', cross),
                         [r['blc'] for r in table if r['proof'] == 'cross'])
        self.assertEqual([(r['bits'], r['vs83']) for r in table if r['proof'] == 'cross'],
                         [('86', 'below')])
        by_path = {r['proof']: r['body'] for r in table if r['proof'] in
                   ('flat-first', 'flat-second', 'pair', 'seed', 'slot-3')}
        self.assertEqual(by_path, {
            'flat-first': '((((m ((m H) m)) m) m) m)',
            'flat-second': '(((m (((m H) m) m)) m) m)',
            'pair': '((m ((((m H) m) m) m)) m)',
            'seed': '(((((m H) (m m)) m) m) m)',
            'slot-3': '(((((m H) m) m) m) (m m))'})
        self.assertEqual(sum(r['kind'] == 'feedback' and r['d'] == '3' and
                             r['c'] == '1' for r in table), 21)

    def test_rebuild(self):
        fresh = {'count': [], 'source': []}
        for key, row in sh.rows(86):
            fresh[key].append({k: str(v) for k, v in row.items()})
        for key, table in fresh.items():
            self.assertCountEqual([tuple(sorted(r.items())) for r in table],
                                  [tuple(sorted(r.items())) for r in read(key)])

    def test_one_copy(self):
        for small, big in [(Direct(1, 16, 2), Direct(1, 27, 3)),
                           (Direct(1, 1, 2), Direct(1, 2**5000, 2)),
                           (Direct(1, 2, 3), Direct(1, 2, 4))]:
            self.assertEqual(compare(small, big), -1)
            self.assertEqual(compare(big, small), 1)
            self.assertEqual(compare(big, big), 0)
        self.assertIsNone(compare(Direct(1, 27, 3), Direct(1, 16, 100)))
        self.assertIsNone(compare(Direct(1, 27, 3), Direct(2, 27, 3)))

    def test_interleaving(self):
        programs = [Direct(1, 3, 3), Direct(1, 3, 4), Direct(2, 2, 2),
                    Direct(1, 4, 2), Direct(1, 16, 2), Direct(1, 27, 3)]
        for i, small in enumerate(programs):
            for big in programs[i+1:]:
                self.assertEqual(compare(small, big), -1)
                self.assertEqual(compare(big, small), 1)
        self.assertIsNone(compare(Direct(1, 3, 5), Direct(2, 2, 2)))
        self.assertIsNone(compare(Direct(1, 4, 2), Direct(2, 2, 3)))
        self.assertIsNone(compare(Direct(1, 4, 2), Direct(1, 3, 5)))

    def test_trade(self):
        for bound in (2, 3, 10, 2**128-1, 2**128, 2**128+1, 2**5000):
            self.assertEqual(capacity(2, bound), min(bound, 2**128))
            self.assertEqual(capacity(3, bound), bound)
        a = Direct(2, 4, 2)
        b = Direct(2, 3, 3)
        self.assertEqual(compare(a, b), 1)
        self.assertEqual(compare(b, a), -1)
        self.assertEqual(compare(a, a), 0)
        self.assertEqual(compare(a, Direct(2, 4, 8)), -1)
        self.assertIsNone(compare(a, Direct(2, 3, 2**128+1)))
        self.assertEqual(compare(a, Direct(2, 2, 2**128+1)), 1)
        self.assertEqual(compare(Direct(3, 2, 2), Direct(3, 1, 2**128)), 1)
        with self.assertRaises(ValueError):
            compare(a, Direct(2, 0, 3))

    def test_cross(self):
        challenger = Direct(3, 2, 2)
        for two in (Direct(2, 3, 2), Direct(2, 3, 3), Direct(2, 4, 2), Direct(2, 99, 7)):
            for three in (challenger, Direct(3, 1, 2**128)):
                self.assertEqual(compare(two, three), 1)
                self.assertEqual(compare(three, two), -1)
        for a, b in ((Direct(2, 2, 3), challenger),
                     (Direct(2, 2, 2**128+1), Direct(3, 3, 2)),
                     (Direct(2, 3, 2), Direct(3, 1, 2**128+1)),
                     (Direct(2, 4, 2), Direct(3, 2, 3)),
                     (Direct(2, 4, 2), Direct(3, 3, 2)),
                     (Direct(4, 4, 2), challenger)):
            self.assertIsNone(compare(a, b))
            self.assertIsNone(compare(b, a))

    def test_third(self):
        for n in (2, 3, 42, 2**128, 2**5000):
            self.assertEqual(compare(Direct(3, 2, n), Direct(2, 2, n)), 1)
            self.assertEqual(compare(Direct(2, 2, n), Direct(3, 2, n)), -1)
        for two, three in ((Direct(2, 1, 2**128), Direct(3, 2, 2)),
                           (Direct(2, 2, 2**128), Direct(3, 3, 2)),
                           (Direct(2, 1, 2**128+1), Direct(3, 3, 2))):
            self.assertEqual(compare(three, two), 1)
            self.assertEqual(compare(two, three), -1)

    def test_malformed(self):
        h = sh.operator(3, 2)
        for term in (0, (h, h), (0, (0,)), sh.operator(2, 1)):
            with self.assertRaises(ValueError):
                sh.parse_source(blc.encode(((term,), sh.numeral(2))), h, 2)
        with self.assertRaises(ValueError):
            sh.parse_source(blc.encode(((h,), sh.numeral(3))), h, 2)


if __name__ == '__main__':
    unittest.main()
