import unittest

import blc
import exchange653 as e
from atlas import numeral
from test_feedback_ladder import normal


class ExchangeSizes(unittest.TestCase):
    def test_sources(self):
        e.check_sources()
        self.assertEqual(len(set(e.ORDER)), 6)

    def test_right_clocks(self):
        step = blc.parse(e.I)[0][0][1]
        terms = [(((q, step), 0),)
                 for q in (0, (0, 0), (0, (0, 0)), ((0, 0), 0))]
        self.assertEqual(blc.encode(terms[0]), e.I)
        self.assertEqual(blc.encode(terms[1]), "000101011010000110000101101101010")
        for i, t in enumerate(terms):
            clock = e.right_clock(t)
            z = (0,) if clock.accepts_zero else numeral(0)
            self.assertEqual(normal((t, numeral(0))), z)
            for j, u in enumerate(terms):
                self.assertEqual(e.compare_right(t, u), (i > j) - (i < j))
        self.assertIsNone(e.compare_right(terms[0], blc.parse(e.P)))
        self.assertIsNone(e.right_clock(((((0,), step), 0),)))

    def test_progressions(self):
        for base in range(24, 36):
            p, q, rows = e.audit(base)
            self.assertTrue(rows)
            self.assertTrue(p[4] <= 20 and q[0] <= 5)

    def test_probe_size_and_shifts(self):
        for n in (1, 2, 3):
            t = normal((blc.parse(e.PROBE), numeral(n)))
            self.assertEqual(e.probe_size(n), len(blc.encode(t)))

    def test_first_right_rank(self):
        step = blc.parse(e.I)[0][0][1]
        for n in range(2, 8):
            size = len(blc.encode(normal((step, numeral(n)))))
            for bits in (1, 3, 5, 25):
                self.assertEqual(e.right_low_bits(n, bits, 1), size % (1 << bits))
        # One application at ranks (1,1) already produces 16 copies.
        g = blc.parse(e.D)[0][0][0][1]
        b = normal((g, numeral(2)))
        self.assertEqual(normal((b, numeral(2))), numeral(16))
        self.assertEqual(len(blc.encode(normal((b, b)))), (22 << 16) - 18)

    def test_clipping(self):
        for n in (2, 3, 7, 30):
            for cap in (1, 4, 17, 1000):
                self.assertEqual(e.right_counts(n, 5, cap),
                                 (min(n, cap),) * 2 + (cap,) * 4)
                size1 = (5 * n + 12) * (1 << n) - 5 * n - 8
                signed = size1 if n % 2 else -size1 - 2
                self.assertEqual(e.right_low_bits(n, cap), signed % (1 << cap))
        with self.assertRaises(ValueError):
            e.right_counts(1, 2, 3)
        with self.assertRaises(ValueError):
            e.right_counts(2, 1, 0)

    def test_small_exchange_and_list(self):
        for bits in (e.P, e.Q):
            self.assertEqual(normal((blc.parse(bits), numeral(2))), numeral(16))
        list_step = blc.parse(e.L)[0][0][1]
        for n in (2, 3):
            size = len(blc.encode(normal((list_step, numeral(n)))))
            self.assertEqual(size, 4 + n**n * (5*n + 8))


if __name__ == "__main__":
    unittest.main()
