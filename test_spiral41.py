import unittest

from ait_replay import output
from blc import parse
from blocks_bound import named
from spiral41 import prove


class TestSpiral41(unittest.TestCase):
    def test_examples(self):
        for t in (parse("01000110100001100000010111001100111101010"),
                  named(r"D (\d.d (\a\b.a (b (b (d b))) b))"),
                  named(r"D (\d.d (\a\b.a (b b (b (d b))) b))")):
            self.assertEqual(prove(t), ("no", "permanent-pair-at-two"))
            self.assertEqual([output(t, n) for n in range(2)], [0, 1])

    def test_guard(self):
        for t in (named(r"D (\d.d (\a\b.a (d b) b))"),
                  named(r"D (\d.d (\a\b.a (b (d a)) b))"),
                  named(r"D (\d.d (\a\b.a (b b b (b (d b))) b))"),
                  named(r"D D")):
            self.assertIsNone(prove(t))


if __name__ == "__main__":
    unittest.main()
