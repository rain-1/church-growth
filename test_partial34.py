"""Checks on the census, syntax, recurrence and negative certificates of notes 293–301."""
import ast
from collections import Counter
import unittest

import blc
import ceiling34
import clocks34
import finish41b
import fixed34
import packet34
import partial34 as race
import partial_reset
import reject34
from atlas import numeral
from blocks_bound import named
from negative42 import observe


def rows(name):
    return race.read(race.OUT / (name + '.csv'))


class Comparison(unittest.TestCase):
    def test_accounting(self):
        counts = {r['method']: int(r['count']) for r in rows('counts')}
        self.assertEqual(sum(counts.values()), blc.count('bits', 34))
        self.assertEqual(sum(blc.count('bits', n) for n in range(35)), 7199335)
        screen = rows('screen')
        self.assertEqual(counts['open'], len(screen))
        self.assertEqual(len({r['program'] for r in screen}), len(screen))
        self.assertEqual(Counter(r['verdict'] for r in screen),
                         {'open': 38, 'nontotal': 125, 'below': 12938})
        rivals = rows('rivals')
        self.assertEqual([r['program'] for r in rivals],
                         [r['program'] for r in screen if r['verdict'] != 'below'])
        self.assertEqual(Counter(r['proof'].split('-')[0] for r in rivals),
                         {'rivals': 74, 'ceiling': 21, 'reject': 40, 'packet': 19, 'reset': 9})
        self.assertEqual(Counter(r['record'] for r in rivals),
                         {'winner': 1, 'open': 1, 'below': 161})
        for r in rivals:
            f = blc.parse(r['program'])
            self.assertEqual(r['record'] == 'winner', f == fixed34.FIXED)
            self.assertEqual(r['record'] == 'open', f == fixed34.EVEN)
            if r['record'] == 'open':
                self.assertEqual(r['exclusion'], 'note-298@6')
            if r['proof'].startswith('reset-'):
                self.assertEqual(r['proof'], 'reset-' + fixed34.recognize(f))
        self.assertEqual(list(race.earlier()), rows('prior'))
        self.assertEqual(Counter(r['record'] for r in rows('prior')), {'below': 2, 'open': 4})

    def test_reprice_all_word_rules(self):
        audit = rows('words')
        self.assertEqual(list(race.words(rows('screen'))), audit)
        self.assertEqual(Counter(r['proof'].split('-')[0] for r in audit),
                         {'data': 887, 'clocks': 59, 'ceiling': 3})
        self.assertEqual(sum(r['proof'] == 'clocks-clock' for r in audit), 55)

    def test_proof_paths(self):
        paths = rows('paths')
        self.assertEqual(len(paths), 18)
        labels = {r['program']: r['proof'] for r in rows('prior') + rows('rivals')
                  if r['proof'].startswith('packet-subterm-')}
        self.assertEqual(set(labels), {r['program'] for r in paths})
        for row in paths:
            b = row['program']
            f = blc.parse(b)
            path = ast.literal_eval(row['path'])
            i = int(row['entry'])
            self.assertEqual(labels[b], f'packet-subterm-{i}-{len(path)-i}')
            self.assertTrue(packet34.check(f, (path, i)))
            self.assertFalse(packet34.check(f, (path, len(path))))
            self.assertFalse(packet34.check(f, ([0] + path[1:], i)))
            self.assertFalse(packet34.check(f, (path + [0], i)))
            self.assertIsNone(packet34.certificate(f, limit=0))
        for b in ('0100011010000001011100011100110110', '0100011010000001010111010110001110'):
            self.assertIsNone(packet34.decode(blc.parse(b)))


class Mathematics(unittest.TestCase):
    def test_reset(self):
        self.assertEqual(blc.encode(fixed34.FIXED), '0001011000011000000101101101111010')
        self.assertEqual(blc.encode(fixed34.EVEN), '0001011000011000000101101111011010')
        self.assertIsNone(fixed34.recognize(blc.parse(partial_reset.BITS)))
        self.assertEqual([observe(fixed34.FIXED, n) for n in range(3)],
                         [0, 'shape', 'shape'])
        for n in range(2, 300):
            self.assertEqual(fixed34.state(n, n) == 'numeral', n % 6 == 0)
            if n >= 6 and n % 2 == 0:
                self.assertGreaterEqual(6 * 2**(n//2-2), n)
                self.assertGreater(6 * 2**(n-2), 3 + 2*(n+5))
        middle = named(r'\m.m (\a\b.b a b a) m m')
        self.assertEqual([observe(middle, n) for n in range(2)], ['shape', 1])
        # At two the direct evaluator runs out of fuel. Check the rigid
        # single-binder form on representative powers from the proof.
        for r in range(1, 6):
            u = named(r'\m\b.b m b m')
            power = (numeral(r), (u, numeral(2)))
            self.assertEqual(observe((power,), 2), 'shape')
        for step, label in fixed34.STEPS.items():
            body = (((0, 0), step), 0)
            if label != 'internal':
                body = body, 0
            self.assertEqual(fixed34.recognize((body,)), label)

    def test_strip(self):
        # Check the recurrence at both boundaries, varying the unknown even count.
        for q in (4, 8, 16, 32):
            for a in range(q + 5):
                for b in range(max(a + 2 - q, 1), a + q):
                    expected = fixed34.strip(q, a, b)
                    v = a
                    for j in range(q + 4):
                        v = fixed34.strip(q, b-1, v)
                        if j in (q-1, q+1, q+3):
                            self.assertEqual(v, expected)
        with self.assertRaises(ValueError):
            fixed34.strip(4, 2, 6)
        act, y = finish41b.table(finish41b.GAP)
        try:
            for a in range(9):
                for b in range(9):
                    h = 2 * fixed34.strip(256, a, b)
                    for arg in (y(2*b), (2*b, 256)):
                        self.assertEqual(act(y(2*a+1), arg)[0], h)
        finally:
            act.cache_clear()

    def test_odd_return(self):
        # q need only be odd here. Simulate the forced swaps, keeping
        # the immediately surrounding operator when the right index hits 1.
        for q in (5, 7, 27, 125):
            for j in range(2, 201):
                i, k = 2, j
                swaps = 0
                wrapper = None
                while (i, k) != (1, q):
                    if k == 1:
                        self.assertEqual(wrapper, i)
                        i, k, wrapper = wrapper, q+i-1, None
                    else:
                        self.assertGreater(i, 1)
                        i, k = k-1, i-1
                        wrapper = i
                        swaps += 1
                    self.assertLessEqual(swaps, j+q)
                self.assertEqual(swaps, j-1 + (q-1 if j % 2 else 0))

    def test_refusals(self):
        f = blc.parse('0001000110100001011101000000011110')
        self.assertEqual(reject34.reject34(f), 'layer-descent')
        self.assertIsNone(reject34.reject34(f, budget=0))
        self.assertIsNone(reject34.reject34(named(r'\x.x')))
        g = blc.parse('0001011000011000011001110000011010')
        self.assertTrue(ceiling34.words(g))
        self.assertFalse(ceiling34.words(g, fuel=0))
        for f in (fixed34.FIXED, fixed34.EVEN, blc.parse(partial_reset.BITS)):
            for prover in (clocks34.prove, ceiling34.prove, reject34.reject34, packet34.bound):
                self.assertIsNone(prover(f))


if __name__ == '__main__':
    unittest.main()
