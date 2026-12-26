import unittest

from ait_replay import output
from blc import parse
from blocks_bound import named
from loop41 import B, F, g, prove
from symbolic import D


class TestLoop41(unittest.TestCase):
    def test_source(self):
        t = parse("01000110100001100000010101011110101101010")
        self.assertEqual(t, (D, F))
        self.assertEqual(prove(t), ("no", "delayed-self-application"))
        self.assertEqual([output(t, n) for n in range(2)], [0, 1])

    def test_independent_clocks(self):
        u = ((((0, 0), g((2, 2))), B), 0)
        self.assertIsNotNone(prove(((u, 0),)))
        self.assertIsNotNone(prove((((D, F), (0, 0)),)))
        self.assertIsNone(prove(((((0, g(1)), B), 0),)))
        self.assertIsNone(prove(((((0, g(2)), F), 0),)))
        self.assertIsNone(prove((((D, F), named(r"Z")),)))
        self.assertIsNone(prove((D, D)))


if __name__ == "__main__":
    unittest.main()
