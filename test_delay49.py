"""Report 453. Delayed failure and the necessity of a head context check."""
import unittest

from iteration_delay49 import WITNESSES, confirm, delay, forced, shift_check, third
from focus49 import DELTA, IDENTITY, OMEGA
from verify_61 import app, encode, parse


class Later(unittest.TestCase):
    def test_examples(self):
        for bits, counts in zip(WITNESSES, ((1, 2), (2, 1))):
            d = parse(bits)
            self.assertEqual(third(d), ([1, 4], counts))
            self.assertEqual(len(encode(delay(d))), 41)
            for i in range(8):
                shift_check(d, i)

    def test_demand(self):
        self.assertIsNone(forced(((IDENTITY,), OMEGA)))
        self.assertEqual(forced((1, OMEGA)), (1, 0))
        # Seeing I I twice during I I I is not a cycle.
        self.assertIsNone(forced(app(IDENTITY, IDENTITY, IDENTITY)))
        self.assertEqual(confirm(OMEGA, 1), 0)
        with self.assertRaises(ValueError):
            confirm((IDENTITY, IDENTITY), 1)
        self.assertIsNone(third(DELTA))

    def test_shift(self):
        d = parse("00000101101001110110")
        self.assertIsNotNone(third(delay(d)))
        for i in range(8):
            shift_check(OMEGA, i)
        with self.assertRaises(ValueError):
            delay(1)


if __name__ == "__main__":
    unittest.main()
