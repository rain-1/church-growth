from collections import Counter
import unittest

import blc
import landmarks
import tromp_ladder as ladder
from ait_replay import output
from test_ait import trees


class ProductClock(unittest.TestCase):
    def test_quadratic(self):
        q = ladder.product_program((0, 0))
        self.assertEqual(blc.encode(q), "000101010110011000000001010110111011010101010")
        self.assertEqual((output(q, 0), output(q, 1)), (0, 1))
        self.assertEqual(landmarks.recognize(q).compare("diag"), 1)
        self.assertEqual(ladder.compare(q, ladder.program()), 1)
        old = ladder.program((0, 0))
        self.assertIsNone(ladder.compare(q, old))  # old clock fails at zero
        self.assertEqual(ladder.clocks(q)[0].compare(ladder.clocks(old)[0]), -1)
        self.assertEqual(ladder.compare(q, ladder.program((0, 0), (0, 0))), -1)

    def test_products(self):
        pair = (0, 0)
        mixed = ladder.product_program((0, pair))
        other = ladder.product_program((pair, 0))
        square = ladder.product_program((pair, pair), pair)
        self.assertEqual(ladder.compare(mixed, other), 0)
        self.assertEqual(ladder.compare(mixed, ladder.product_program((0, 0, 0))), 1)
        self.assertEqual(ladder.compare(square, mixed), 1)
        self.assertEqual(ladder.compare(mixed, ladder.program((0, pair), pair)), -1)
        self.assertEqual(ladder.compare(ladder.product_program((pair, 0), pair), other), 1)

    def test_boundaries(self):
        words = [q for i in range(1, 4) for q in trees(i)]
        for a in words:
            for b in words:
                for c in words:
                    for seed in words:
                        term = ladder.product_program((a, b, c), seed)
                        bits = blc.encode(term)
                        q, r = ladder.clocks(blc.parse(bits))
                        self.assertEqual(len(bits), 33 + 4*(q.leaves + r.leaves))
                        self.assertEqual(output(term, 0), 0 if ladder.strict((q, r)) else "I")
                        self.assertEqual(output(term, 1), 1)

    def test_power(self):
        # Observe the operator count without producing the giant Church result.
        # Replace H by a rigid letter under the two numeral binders.
        for n in range(2, 6):
            for clock, expected in [((0, 0), n*n), ((0, (0, 0)), n**(n+1))]:
                p = 1
                for factor in reversed(clock):
                    p = (2 if factor == 0 else (2, 2)), p
                self.assertEqual(output(((((p, 0),),),), n), expected)

    def test_rejections(self):
        with self.assertRaises(ValueError):
            ladder.product_program(())
        self.assertIsNone(ladder.clocks(((((ladder.H, 0), 0), 0),)))
        self.assertIsNone(ladder.clocks(ladder.product_program((0, (0,)))))

    def test_one_h(self):
        def bodies(m):
            if m == 0:
                yield ladder.H
            for i in range(1, m + 1):
                for q in trees(i):
                    for body in bodies(m - i):
                        yield q, body
                        yield body, q

        counts, winners = Counter(), []
        for m, num in enumerate([1, 2, 6, 20, 70, 252]):
            terms = set(bodies(m))
            self.assertEqual(len(terms), num)
            for body in terms:
                t = (body,)
                self.assertEqual(len(blc.encode(t)), 25 + 4*m)
                sign = ladder.one_h(t)
                counts[sign] += 1
                if sign == "above":
                    self.assertEqual(output(t, 1), 1)
                    if output(t, 0) == 0:
                        winners.append(t)
        self.assertEqual(counts, {"non-numerical": 297, "below": 51, "above": 3})
        self.assertEqual(winners, [ladder.product_program((0, 0))])
        self.assertIsNone(ladder.one_h((0,)))
        self.assertIsNone(ladder.one_h(((ladder.H, ladder.H),)))
