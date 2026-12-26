"""Regressions for note 233. Python 3.10+."""
from collections import Counter
import csv
import unittest

import blc
import flow42 as p
from negative42 import observe


class Application(unittest.TestCase):
    def test_clocks(self):
        self.assertTrue(p.divides((1,), (1, 1)))
        self.assertFalse(p.divides((1,), (2,)))
        self.assertTrue(p.above((2,), (1,)))
        self.assertTrue(p.above(None, (1,)))
        self.assertFalse(p.above(None, None))
        self.assertFalse(p.divides(None, None))

    def test_shortcuts(self):
        # C1 is a literal, I is not. A returned constant over a numeral
        # has at least three lambdas even if that numeral is enormous.
        self.assertEqual(p.prove((p.I,))[0], 'no')
        self.assertEqual(p.prove(((((1, 0),),),))[0], 'yes')
        self.assertEqual(p.prove(((1,),)), ('no', 'third-binder', 3))

    def test_cases(self):
        with open('results/strict42.csv') as f:
            programs = {int(r['row']):blc.parse(r['program']) for r in csv.DictReader(f)
                        if r['bits']=='42'}
        groups = {
            'cyclic-stack': (122, 136),
            'deferred-spine': (92, 94, 101, 102, 104, 109, 141, 143, 144, 172, 181, 196, 211, 236, 293),
            'identity-probe': (93, 146, 147, 155),
            'shrinking-function': (117, 118, 119),
            'stack-envelope': (41, 203),
            'staircase': (142, 175, 182, 188, 193, 216, 231, 232, 290),
        }
        inspected = Counter()
        for rule, rows in groups.items():
            for i in rows:
                t = programs[i]
                self.assertEqual(p.prove(t), ('yes', rule), i)
                for n in range(5):
                    k = observe(t, n, budget=4096)
                    self.assertNotIsInstance(k, str, (i, n, k))
                    inspected[k is not None] += 1
        self.assertEqual(inspected[True], 156)

    def test_negative(self):
        with open('results/strict42.csv') as f:
            r = next(r for r in csv.DictReader(f) if r['bits']=='44' and r['row']=='742')
        self.assertEqual(p.prove(blc.parse(r['program'])), ('no', 'third-binder', 3))

    def test_timer(self):
        # m=n, w(a)=a. The final I is erased by the outer K stack.
        op = ((((1, (((2, 1),),)), 0), p.I),)
        self.assertEqual(p.prove((((0, op), 0),))[0], 'yes')
        # A nonnumerical w(a) invalidates the first transition.
        bad = ((((1, (((2, 1),),)), p.I), p.I),)
        self.assertNotEqual((p.prove((((0, bad), 0),)) or ('?',))[0], 'yes')

    def test_short_word(self):
        # With one I the initial reversal stack has size n, leaving
        # one unspent reversal after the n-1 remaining updates.
        op = ((((1, (p.R,)), p.I),),)
        t = (((0, op), 0),)
        self.assertEqual(observe(t, 2), 'shape')
        self.assertNotEqual((p.prove(t) or ('?',))[0], 'yes')


if __name__ == '__main__':
    unittest.main()
