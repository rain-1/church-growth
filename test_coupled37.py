"""Numerical table and syntax checks for note 305."""
import unittest

import blc
import coupled41
import coupled37 as proof
from blocks_bound import named
from negative42 import observe


class Coupled(unittest.TestCase):
    def test_syntax(self):
        f = blc.parse(proof.BITS)
        self.assertEqual(f, named(r'\m.m (\x.x (\a\b.b x a)) m'))
        self.assertEqual(proof.prove(f), 'coupled')
        self.assertEqual([observe(f, n) for n in range(3)], [0, 'shape', 'shape'])
        self.assertEqual(proof.prove(named(
            r'\m.m m (\x.x (\a\b.b x a)) (m (m m)) m m')), 'coupled')
        for s in (r'\m.m (\x.x (\a\b.b m a)) m', r'\m.m (\x.x (\a\b.b a x)) m',
                  r'\m.I (\x.x (\a\b.b x a)) m', r'\m.m (\x.x (\a\b.b x a)) I'):
            self.assertIsNone(proof.prove(named(s)))

    def test_table(self):
        for q in (4, 6, 8, 16, 24):
            lower = q*3
            step = coupled41.finite(q=q, long=lower)
            for a in range(lower+6):
                for b in range(lower+6):
                    if max(a, b) > lower and not (
                            a >= 3 and b >= 4 and 4-lower <= b-a <= lower-3):
                        continue
                    for p in (False, True):
                        self.assertEqual(proof.table(q, lower, a, b, p),
                                         step(a, b, p), (q, a, b, p))
        for n in range(4, 24, 2):
            q = n**n
            w = n*q
            a = (w-4)//2
            b = a+w//2
            self.assertEqual(proof.table(q, w, a, b), 0)
        with self.assertRaises(ValueError):
            proof.table(4, 12, 100, 2)


if __name__ == '__main__':
    unittest.main()
