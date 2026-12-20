"""Independent controls and examples for the ninth frontier pass."""

import csv
import gzip
import sys
import unittest
from collections import Counter

import blc
import dag38
import dag41
import forcing41
import numerals
import round5
import round9
from census40 import out


class Examples(unittest.TestCase):
    def test_examples(self):
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(10000)
            seen = set()
            for row in round9.rows():
                if row["always"] == "open" or row["proof"] in seen:
                    continue
                seen.add(row["proof"])
                g = blc.parse(row["reduct"])
                self.assertTrue(
                    round9.proves(
                        g,
                        row["always"],
                        row["proof"],
                        int(row["input"]),
                        tuple(map(int, row["parameters"].split())),
                    ),
                    row,
                )
            self.assertIn("observations", seen)
        finally:
            sys.setrecursionlimit(old)

    def test_wide_mod_controls(self):
        # Wide-modulus verdicts must agree with exact evaluation nearby.
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(10000)
            checked = 0
            import round7, round8
            for row in [*round7.rows(), *round8.rows(), *round9.rows()]:
                if row["proof"] not in ("wide-mod", "wide-dag", "wide-div"):
                    continue
                g = blc.parse(row["reduct"])
                k = int(row["input"])
                if row["proof"] == "wide-mod":
                    mod = int(row["parameters"])
                    for n in range(k + mod + 4):
                        self.assertNotEqual(
                            dag41.classify(g, n, max(k, 4), mod, 40000, 2), "-", (row, n)
                        )
                else:
                    self.assertEqual(
                        dag41.classify(g, k, 1000, 12, 120000, 2),
                        "div" if row["proof"] == "wide-div" else "-",
                        row,
                    )
                    self.assertIsNot(numerals.concrete(g, k, 450), True, row)
                checked += 1
            self.assertTrue(checked)
        finally:
            sys.setrecursionlimit(old)

    def test_controls(self):
        for row in round9.rows():
            if row["always"] == "open":
                continue
            g = blc.parse(row["reduct"])
            k = int(row["input"])
            if row["always"] == "yes":
                for n in range(7):
                    self.assertIsNot(numerals.concrete(g, n, 600), False, (row, n))
                    self.assertNotEqual(dag38.classify(g, n, 12, 12, 1000), "-", (row, n))
            else:
                self.assertIsNot(numerals.concrete(g, k, 450), True, row)


class Controls(unittest.TestCase):
    def test_ordered_list(self):
        with (round9.LEDGER.parent / "remaining44.csv").open() as stream:
            for saved, calculated in zip(csv.reader(stream), round5.remaining(), strict=True):
                self.assertEqual(saved, list(map(str, calculated)))

    def test_reducts(self):
        import frontier44

        remaining = set(frontier44.cases())
        resolved = round9.resolved(round9.rows())
        self.assertTrue(remaining.isdisjoint(resolved))
        count = Counter()
        for n in range(41, 45):
            with gzip.open(out(n) / "proofs.csv.gz", "rt") as stream:
                for row in csv.DictReader(stream):
                    if row["phase"] != "round9":
                        continue
                    b = row["reduct"]
                    self.assertIn(b, resolved)
                    src, t, r, k = resolved[b]
                    self.assertEqual(
                        (src, row["always"], row["proof"], int(row["input"])), (src, t, r, k)
                    )
                    count[b] += 1
        self.assertTrue(count)
        self.assertEqual(set(count.values()), {1})
