from unittest import TestCase
from unittest.mock import patch

import gap643
from gap639 import SOURCE


class Decorated(TestCase):
    def test_cells(self):
        self.assertEqual(gap643.check(), (4092, 14656, 15582, 926))
        self.assertEqual(gap643.prove(SOURCE), "below-L")
        self.assertIsNone(gap643.prove(SOURCE[1]))

    def test_crossing(self):
        # The distance from the mark, not absolute height, controls the switch.
        for r in range(6, 23, 4):
            for l in range(2, 23, 4):
                stop = r - (1 if l == 2 else 3)
                for m in range(1, r + 5):
                    s = (l + m, l)
                    expected = (
                        () if m % 2 and m < stop else gap643.power(gap643.parent(s))
                    )
                    for y in (s, gap643.power(s)):
                        self.assertEqual(gap643.finite((r,), y), expected)
                    self.assertEqual(gap643.finite(s, (-r,)), () if m % 2 else (1 - r,))

    def test_counterexample_to_wrong_invariant(self):
        trial, _ = gap643.closure()
        real = gap643.predict

        def wrong(l, y):
            if l == 5 and y == (-5,):
                return (-5,)
            return real(l, y)

        with patch.object(gap643, "predict", wrong), self.assertRaises(AssertionError):
            gap643.suite(trial)

    def test_unlicensed_product(self):
        trial, _ = gap643.closure()
        with self.assertRaises(AssertionError):
            gap643.evaluate(trial)((47,), (-2,))
        with self.assertRaises(AssertionError):
            gap643.evaluate(trial)((46, 2), (-6,))
