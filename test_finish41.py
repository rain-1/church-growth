import unittest

from blc import parse
from blocks_bound import named
from symbolic import D
import finish41


class TestFinish41(unittest.TestCase):
    def test_originals(self):
        for bits, expected in {
            '00010001011010011011001100000010111010110': ('no', 'tower-builder-three'),
            '01000110100000010001100110011011100111010': ('yes', 'periodic-heights'),
            '01000110100000010111001011011000011011010': ('yes', 'depth-preservation-left'),
            '01000110100000010101101100111000011011010': ('yes', 'depth-preservation-right'),
        }.items():
            self.assertEqual(finish41.prove(parse(bits)), expected)

    def test_clocks(self):
        body = 1
        for r in range(1, 13):
            body = ((1, 0), body)
            term = (D, ((body,),))
            self.assertEqual(finish41.prove(term)[0], 'no' if r < 3 else 'yes')

    def test_checks_cycle_proposals(self):
        pre, rows = finish41.ODD
        bad = pre, rows[:7] + ('000000001',) + rows[8:]
        with self.assertRaises(finish41.Unsupported):
            finish41.check_table(bad, 1)
        with self.assertRaises(finish41.Unsupported):
            finish41.orbit(lambda x: (x+1) % 3, 0, 1)

    def test_other_depth_programs(self):
        ok = named(r"\m.m m (\a\b.b a (a (\c.c b)) b) (\c.c m) m")
        zero_fails = named(r"\m.m (\a\b.b a (a (\c.c b)) b) (\c.c m) m")
        too_high = named(r"\m.m m (\a\b.\c.c b) (\c.c m) m")
        self.assertEqual(finish41.prove(ok), ('yes', 'depth-preservation'))
        self.assertIsNone(finish41.prove(zero_fails))
        self.assertIsNone(finish41.prove(too_high))
        self.assertIsNone(finish41.prove(named(r"\m.m m")))
        self.assertIsNone(finish41.prove(named(r"D D")))


if __name__ == "__main__":
    unittest.main()
