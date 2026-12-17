import csv
from collections import Counter
from pathlib import Path
import unittest

import atlas as a
import blc
import normal_size
import positive
import study


class Tests(unittest.TestCase):
    def test_enumeration(self):
        for n in range(4, 21):
            terms = list(blc.generate("bits", n))
            self.assertEqual(len(set(terms)), blc.count("bits", n))
            for f in terms:
                self.assertEqual(blc.parse(blc.encode(f)), f)
                self.assertEqual(len(blc.encode(f)), n)
                status = a.classify(f, 0)[1]
                self.assertEqual(status, "nowhere" if f in (a.OMEGA, (a.OMEGA,)) else "total")

    def test_sizes(self):
        for n in range(12):
            t = a.numeral(n)
            self.assertEqual(len(blc.encode(t)), 5*n+6)
            self.assertEqual(a.point(a.I, n), 5*n+6)
        for n in range(3):
            cases = [(f, a.numeral(n)) for i in range(4, 13) for f in blc.generate("bits", i)]
            sizes = [normal_size.stack(t).bits for t in cases]
            self.assertEqual(sizes, [normal_size.trees(t).bits for t in cases])
            self.assertEqual(max(sizes), study.envelope12(n))

    def test_hierarchy(self):
        for i in range(8):
            f = a.grow(i)
            self.assertEqual(len(blc.encode(f)), 8+10*i)
            self.assertTrue(positive.validate(f, positive.search(f)))
            self.assertEqual(a.point(f, 0), 6 if i else 4)
        self.assertEqual(a.point(a.grow(1), 2), 1286)
        self.assertEqual(a.point(a.grow(1), 2, 2), "?")

    def test_domains(self):
        for _, f in study.examples():
            self.assertEqual(f, blc.parse(blc.encode(f)))
        for k in range(6):
            f = a.except_at(a.numeral(k))
            self.assertIsNone(positive.search(f))
            for n in range(6):
                t = f, a.numeral(n)
                if n == k:
                    self.assertIn(blc.run(t, 2000).status, ("loop", "pump"))
                else:
                    self.assertEqual(normal_size.stack(t).bits, 4)
        for k in range(1, 7):
            seed = k-1
            for _ in range(k):
                seed = (seed,)
            f = a.append_dup(seed)
            for n in range(1, 10):
                self.assertEqual(a.point(f, n), 8+2*(k-n) if n <= k else "D")

    def test_archive(self):
        with Path("results/atlas.csv").open() as src:
            rows = list(csv.DictReader(src))
        self.assertEqual(len(rows), 19048)
        self.assertEqual(len({r["program"] for r in rows}), len(rows))
        self.assertEqual(Counter(r["status"] for r in rows),
                         dict(total=18933, nowhere=2, mixed=3, open=88, **{"non-total":22}))
        for row in rows:
            f = blc.parse(row["program"])
            if row["positive_policy"]:
                p = positive.attempt(f, row["positive_policy"], 3000)
                self.assertEqual(p["judgments"], int(row["judgments"]))
            if row["status"] == "total":
                self.assertTrue(row["positive_policy"])
                self.assertEqual(a.point(f, 0), int(row["0"]))
            for n in range(5):
                if row[str(n)] == "D":
                    self.assertEqual(a.point(f, n), "D")
