import csv
from collections import Counter
from pathlib import Path
import unittest

import atlas as a
import blc
import domains
import first_failure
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
        self.assertEqual(len(rows), 353623)
        self.assertEqual(len({r["program"] for r in rows}), len(rows))
        self.assertEqual(Counter(r["status"] for r in rows),
                         dict(total=352805, nowhere=663, mixed=155))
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
                    self.assertLessEqual(domains.cutoff(f)[0], n)

    def test_first_failure(self):
        rows = first_failure.verify()
        self.assertEqual(Counter(k for _, k, _ in rows), {0: 663, 1: 115, 2: 36, 3: 4})
        self.assertEqual([b for b, k, _ in rows if k == 3 and len(b) < 28], ["000101100001100001101000110"])
        self.assertEqual(min(len(b) for b, k, _ in rows if k), 24)
        self.assertEqual(min(len(b) for b, _, _ in rows), 18)
        self.assertEqual([b for b, k, _ in rows if k == 2 and len(b) < 26], ["000101100001100001101010"])
        for m in range(8):
            f = first_failure.delayed(a.numeral(m))
            self.assertEqual(len(blc.encode(f)), 31+5*m+6)
            self.assertEqual(a.point(f, 0), 3*m+4)
            for n in range(1, m+4):
                self.assertEqual(a.point(f, n), 8+2*(m+1-n) if n <= m+1 else "D")

    def test_safety(self):
        for _, f in study.examples():
            self.assertIsNone(domains.nowhere(f))
        # The argument can erase the loop, or force it.
        self.assertIsNone(domains.nowhere(((0, a.OMEGA),)))
        self.assertTrue(domains.nowhere((a.OMEGA,)))
        for bits in ("000110010001101000011010", "000101100001100001101010"):
            f = blc.parse(bits)
            for policy in positive.EXTRA:
                self.assertIsNone(positive.attempt(f, policy, 3000))
        for k in range(2, 6):
            body = 0
            for _ in range(k-1):
                body = body, 0
            t = (body,)
            for f in [((t, (0, t)),), (((0, t), t),)]:
                self.assertEqual(domains.cutoff(f), (1, "self"))
                self.assertEqual(a.point(f, 1), "D")

    def test_size_laws(self):
        for bits, formula in [
            ("000110000001100110110", lambda n: 11*n+4),
            ("000110000001110011010", lambda n: 7+4*2**n if n else 4),
            ("000101100001100011010", lambda n: 5*n+6+2*(n%2)),
        ]:
            f = blc.parse(bits)
            for n in range(10):
                self.assertEqual(a.point(f, n), formula(n))
