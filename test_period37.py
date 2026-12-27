"""Parametric tail proofs in report 304."""
import unittest

import blc
from blocks_bound import named
from negative42 import observe
from reject33 import DOUBLE, THREAD, Outside, Powers
from period37 import K, M, T, X, Periods, bound, output, profile, replay, triangle


class PeriodsTest(unittest.TestCase):
    def test_triangle(self):
        for n in (2, 4, 7):
            for i in range(1, 11):
                for j in range(2, 19):
                    exact = Powers(n, False)
                    self.assertEqual(exact.call(X(i), K(T, j)), triangle(i, j))
        with self.assertRaises(ValueError):
            triangle(4, 1)

    def test_modulus(self):
        # The thread A acts as a three-cycle. A mod-two clock cannot
        # justify an invariant on this orbit, nor can a guaranteed prefix of two.
        self.assertEqual(Periods(7, True).call(('P', X(1), 7), M), K(M))
        for floor, modulus in ((7, 2), (2, 6)):
            with self.assertRaises(Outside):
                Periods(floor, True, modulus).call(('P', X(1), floor), M)

    def test_records(self):
        for thread, bits, hit, misses in (
                (True, THREAD, 1, {1}), (False, DOUBLE, 4, {0, 3, 4, 5})):
            self.assertEqual(observe(blc.parse(bits), hit, 20000), hit)
            self.assertEqual(bound(blc.parse(bits)), 'thread' if thread else 'double')
            self.assertEqual(profile(blc.parse(bits)),
                             tuple('miss' if i in misses else 'loop' for i in range(6)))
            self.assertEqual([(i, output(thread, i)) for i in range(10)
                              if type(output(thread, i)) is int], [(hit, hit)])
            for i in range(7, 100):
                self.assertEqual(output(thread, i), 'miss' if i % 6 in misses else 'loop')
        self.assertEqual(output(True, 6), 'loop')
        self.assertEqual(output(False, 6), 'miss')

    def test_uniform_bases(self):
        for thread, heights in ((True, [6, 4, 9, 6, 10, 9]), (False, [5, 5, 4, 9, 5, 5])):
            proofs = replay(thread)
            self.assertEqual([x[1] for x in proofs], heights)
            for tag, _, _, cycle in proofs:
                if tag == 'loop':
                    self.assertEqual(cycle[0], cycle[-1])
                    self.assertGreater(len(cycle), 1)
                else:
                    self.assertIsNone(cycle)

    def test_recognition(self):
        thread = r"(\t\a.t (a t) (\b.a))"
        double = r"(\t\a.t a t (\b.a))"
        terms = [
            (r"\m.m (m %s) m (\x\y.m)" % thread, 'thread'),
            (r"\m.m m %s (m m) (K (K (m m)))" % thread, 'thread'),
            (r"\m.m %s (m m) (K %s) (K m)" % (double, double), 'double'),
            (r"\m.m m %s m (\x.%s)" % (double, double), 'double'),
        ]
        for term, tag in terms:
            self.assertEqual(bound(named(term)), tag)
        self.assertEqual(profile(named(terms[2][0]))[2], 'miss')
        self.assertEqual(profile(named(terms[3][0]))[2], 'loop')
        for other in (r"\m.m %s m (\x\y.m m)" % thread,
                      r"\m.m %s m (K %s) m" % (double, double),
                      r"\m.m (\a.a (\b\c.c b a)) m", r"\m.m"):
            self.assertIsNone(profile(named(other)))
