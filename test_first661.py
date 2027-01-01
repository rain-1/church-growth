import csv
from pathlib import Path
import unittest

import blc
from atlas import numeral
from blocks_bound import named
from first661 import classify, rule, power_bits
from shortlist35 import nf


class ErasedArguments(unittest.TestCase):
    def test_frontier(self):
        with (Path(__file__).parent / 'results/size652/race32.csv').open() as f:
            rows = [r for r in csv.DictReader(f) if len(r['program']) == 30]
        self.assertEqual(len(rows), 62)
        self.assertEqual(len({r['program'] for r in rows[:18]}), 18)
        for row in rows[:18]:
            t = blc.parse(row['program'])
            self.assertEqual(classify(t), 'primitive')
            for n in range(4):
                nf((t, numeral(n)))

    def test_power_bits(self):
        t = named(r'\m.m (\x\a\z.m (x (\b.z)))')
        for n in range(1, 5):
            self.assertEqual(len(blc.encode(nf((t, numeral(n))))), power_bits(n))

    def test_beyond_frontier(self):
        for text, expected in [
            (r'\m.m m (\x\a\b\z.x (x z z) m (\c.z) x I)', 'neutral-template'),
            (r'\m.m (\x\a\b\z.x z)', 'padding'),
            (r'\m.m (\x\a\b\z.z (x z m I))', 'return-payload'),
            (r'\m.m (\x\a\b\z.m m (x z x))', 'constant-power'),
            (r'\m.m (\x\a\b\z.a (x x))', 'delayed-square'),
            (r'\m.m (\x\a\b\z.x x a)', 'delayed-tail'),
        ]:
            t = named(text)
            self.assertEqual(rule(t), expected)
            nf((t, numeral(2)))

    def test_reject(self):
        self.assertIsNone(classify(blc.parse("00010110000110000101101101010")))
        for text in [r'\m.m (\x\a\z.x z (x m z))',  # unprotected call
                     r'\m.m (\x\a\z.x z (\b.b b b))',  # capture
                     r'\m.m (\x\a\z.x z a)',  # unused slot required
                     r'\m.m (\x\a\z.x z z) m',  # seeded
                     r'\m.m (\x\a\z.z (x z D))',
                     r'\m.m (\x\a\z.x (z z) D)']:
            self.assertIsNone(classify(named(text)), text)


if __name__ == '__main__':
    unittest.main()
