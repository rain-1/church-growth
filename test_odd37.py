"""Numerical cross-checks and syntax tests for the two odd tower results."""
import itertools
import unittest

import blc
from blocks_bound import named
from negative42 import observe
from odd37 import cell, check_strips, reject


P = '000101100001101000000101101110110'
Q = '0001011000011000000101101111011010'


class OddTowers(unittest.TestCase):
    def test_programs(self):
        p, q = map(blc.parse, (P, Q))
        self.assertEqual(p, named(r'\m.m D (\a\b.b m a)'))
        self.assertEqual(q, named(r'\m.m (\x.x (\a\b.b m a)) m'))
        self.assertEqual([observe(p, n) for n in range(3)], ['shape']*3)
        self.assertEqual([observe(q, n) for n in range(3)], [0, 'shape', 'shape'])
        self.assertEqual(reject(p), 'square')
        self.assertEqual(reject(q), 'append')
        t = r'(\a\b.b m a)'
        h = f'(m {t} {t})'
        for term, rule in [
            (r'\m.m m D (\a\b.b (m m) a)', 'square'),
            (r'\m.m (\x.x (\a\b.b (m m) a)) (m (m m)) m', 'append'),
            (rf'\m.{h} {h}', 'diagonal'),
            (rf'\m.D {h}', 'diagonal'),
            (rf'\m.{h} {t}', 'bottom'),
            (rf'\m.m {h} m', 'power'),
            (rf'\m.m {h} (m m)', None),
            (r'\m.m (\x.x (\a\b.b a m)) m', None),
            (r'\m.m (\x.x (\a\b.b x a)) m', None),
            (r'\m.m D (\a\b.b a m)', None),
            (rf'\m.D ({t} {t})', None),
            (rf'\m.m {t} {t}', None),
            (r'\m.m', None),
        ]:
            self.assertEqual(reject(named(term)), rule, term)

    def test_odd_strip(self):
        for q, expected in ((5, 636), (7, 836), (9, 1036),
                            (27, 2836), (51, 5236)):
            self.assertEqual(check_strips(q), expected)
            self.assertIsNone(cell(2*q+1, 3, q, True))
            i = 4*q+1
            j = i-1-2*q
            self.assertEqual(cell(i, j, q, False), j-2)
            self.assertEqual(cell(i, j-2, q, False), 0)

    def test_timing(self):
        for q in (27, 29, 125, 3125):
            for delay in (0, 1, (q+3)//2):
                start = 2 if delay > 1 else 1
                for levels in itertools.chain.from_iterable(
                        itertools.combinations(range(start, 8), k) for k in range(7)):
                    labels = [q**v for v in levels] + [q**8]
                    for k in range(1, 8):
                        x = q**k
                        m = next(z for z in labels if z > x)
                        elapsed = delay + sum((z+1)//2 for z in labels if z <= x)
                        self.assertLess(5*elapsed, 3*x)
                        self.assertGreater(m//2 - m//q, x)
                        self.assertGreater(m-2*(m//q) + 1 - 2*x, (q-4)*x)


if __name__ == '__main__':
    unittest.main()
