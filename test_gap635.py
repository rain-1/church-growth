from unittest import TestCase

from blocks_bound import named
from gap635 import SOURCE, discover
from ranges import program
from shortlist35 import nf
import blc


class Gaps(TestCase):
    def test_source_and_open_identities(self):
        self.assertEqual(blc.encode(SOURCE), program(37, 18675853))
        d = named(r"\b\c.c (c b)")
        h = named(r"\a\b.a (\c.c (c b)) a")
        x, y = 0, 1
        g = (h, (h, x))
        self.assertEqual(nf(((h, h), x)), nf((((d, h), ((d, h), x)), (d, x))))
        self.assertEqual(nf(((h, y), x)), nf(((y, (d, x)), y)))
        self.assertEqual(nf(((d, h), (d, x))), nf((g, (g, x))))
        self.assertEqual(nf((g, x)), nf((((x, (d, (d, x))), x), (h, x))))

    def test_larger_finite_rows(self):
        rules, finite = discover()
        self.assertEqual(len(rules), 59)
        for (residue, gap, powered), offset in rules.items():
            for i in range(24+residue, 73, 4):
                j = (i+gap)*(-1 if powered else 1)
                self.assertEqual(finite(i, j), 0 if offset is None else -i-offset)

    def test_refuse_premature_cycles(self):
        for d in (1, 2):
            with self.assertRaises(AssertionError):
                discover(stride=d)
        with self.assertRaises(ValueError):
            discover(minimum=2)
