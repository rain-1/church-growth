"""Report 454. Recheck the larger and smaller prefixes independently."""
import unittest

from feedback69 import A, BITS, M, R, S, T, U, Y, common, compare, hstep, launch
from verify_61 import app, parse


class Feedback(unittest.TestCase):
    def test_identity(self):
        compare()
        self.assertEqual(common(Y, app(T, A, M), "Y"), (24, 0))

    def test_spine(self):
        t = parse(BITS)
        for _ in range(119):
            t = hstep(t)
        self.assertEqual(t, launch())
        self.assertEqual(t, app(M, *([M]*17), T, M, M, M, (U, U), A, M, M))
        with self.assertRaises(ValueError):
            launch(BITS[:-1])

    def test_extra_operand(self):
        self.assertEqual(hstep(hstep(R)), (app(1, T, M, M),))
        with self.assertRaises(ValueError):
            common(R, S, "unjustified identification")


if __name__ == "__main__":
    unittest.main()
