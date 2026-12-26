import csv
from collections import Counter
from functools import cache
import io
import unittest
from unittest.mock import patch

import blc
import census41_finish as census
import mutual41
import ranges
import reversal_table
import strict39
import strict_reversal as rev
from symbolic import D, I


class Closure(unittest.TestCase):
    def compare(self, filename, expected, *, transfer=False):
        out = io.StringIO()
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(census.FIELDS)
        for bits, (yes, no, left, total_yes) in expected.items():
            counts, overlay = census.audit(bits, transfer=transfer)
            self.assertEqual((counts["open"], counts["yes"]), (left, total_yes))
            self.assertEqual(sum(counts.values()), ranges.size(bits))
            self.assertEqual(Counter(r[5] for r in overlay), Counter(yes=yes, no=no))
            self.assertEqual(len({r[1] for r in overlay}), yes + no)
            for row in overlay:
                self.assertEqual(row[-1] != "", row[5] == "no")
                if row[5] == "no":
                    self.assertGreaterEqual(row[-1], 0)
            writer.writerows(overlay)
        self.assertEqual(out.getvalue().encode(), (census.RESULTS / filename).read_bytes())

    def test_exact_ledger(self):
        self.compare("strict41-finish.csv", {
            39: (12, 2, 0, 7893396), 40: (45, 11, 0, 14589989), 41: (5, 9, 0, 26386937),
        })
        self.assertEqual(sum(ranges.size(n) for n in range(2, 42)), 526039969)
        self.assertEqual(9688712 + 7893396 + 14589989 + 26386937, 58559034)

    def test_transfer(self):
        self.compare("strict41-transfer.csv", {
            42: (3, 0, 394, 48788497), 43: (5, 1, 917, 89013659),
            44: (45, 0, 2164, 165095833),
        }, transfer=True)

    def test_transfer_witness(self):
        t = blc.parse(ranges.program(43, 717931370))
        self.assertEqual(strict39.trace(t), [
            (0, 7), (6, 61), (5, 109), (1, 109), (0, 103), (6, 109), (5, 109), (1, 109),
        ])
        self.assertEqual(census.classify(t), ("no", "strict39", "rigid-height", 7))

    def test_ordinal_templates(self):
        self.assertEqual(list(census.templates()), [(39, 14, {}), (40, 56, {}), (41, 14, {})])

    def test_lookup(self):
        for rank, verdict in [(170992298, ("no", "towers-diverge", "4")),
                              (157839678, ("yes", "swapped-application", "")),
                              (170847530, ("no", "tower-parity", "2"))]:
            self.assertEqual(census.lookup(ranges.program(41, rank)), (rank, *verdict))
        t = ranges.program(39, 0)
        self.assertEqual(census.lookup(t), ranges.lookup(t))
        with self.assertRaises(ValueError):
            census.lookup(blc.encode(I))

    def test_refusals(self):
        self.assertIsNone(census.classify(I))
        self.assertIsNone(census.classify((D, D)))
        with patch.object(census, "METHODS", ()):
            with self.assertRaisesRegex(ValueError, "unresolved"):
                census.audit(39)
        with patch.object(ranges, "rank", return_value=-1):
            with self.assertRaisesRegex(ValueError, "mismatched"):
                list(census.sources(40))
        with patch.object(census, "decisions", return_value=[
                ("yes", "a", "foo", ""), ("no", "b", "bar", 1)]):
            with self.assertRaisesRegex(ValueError, "disagreement"):
                census.classify(I)


class Reversals(unittest.TestCase):
    def test_arithmetic(self):
        self.assertEqual(sum(reversal_table.replay()), 852)
        self.assertEqual(len(rev.TABLE), 10)
        for t, rule in rev.TABLE.items():
            self.assertEqual(rev.prove(t), ("yes", rule))
        with self.assertRaises(reversal_table.Outside):
            reversal_table.audit(1)
        with self.assertRaises(reversal_table.Outside):
            reversal_table.Reversals(20).predict((0, 20), (1, 20))

    def test_odd_descent(self):
        # Direct recursion from note 205. No table interpolation.
        @cache
        def odd(i, j):
            x = max(j - i, i - j - 1, 0)
            count = 1
            while x:
                y = odd(x, i - 1)
                self.assertLess(y, x)
                x = y
                count += 1
            return 0 if count % 2 else i - 1

        for n in range(9, 62, 2):
            self.assertEqual(odd(2, n - 1), 1)
            self.assertEqual(odd(n, n - 4), n - 1)
            self.assertEqual(odd(n - 3, 2*n - 3), 0)

    def test_permanent_head(self):
        self.assertEqual(rev.enter()[-2:], (("R", ("N", None, 2), 76), ("N", None, 76)))
        self.assertEqual(rev.prove(rev.DROP), ("no", "two-combinators"))
        self.assertEqual(rev.prove(rev.SWAP), ("no", "return-pair"))
        self.assertTrue(rev.returns(((rev.G, I), rev.G)))
        self.assertFalse(rev.returns(((rev.G, I), I)))
        self.assertIsNone(rev.prove((rev.G, I)))

    def test_swapped(self):
        self.assertTrue(mutual41.check())
        self.assertEqual(mutual41.prove(mutual41.SOURCE), ("yes", "swapped-application"))
        self.assertIsNone(mutual41.prove(D))
        for i in (97, 98, 10**12, 10**12 + 1):
            for j in (0, 2, 3, i-2, i-1, i, i+1, 2*i+1):
                x = j
                for k in range(1, 5):
                    x = mutual41.step(i, x)
                    if k % 2 == 0:
                        self.assertEqual(x, mutual41.height(i, j))
