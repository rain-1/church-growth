"""Independent finite checks for reports 565 and 566."""
import csv
from collections import Counter
import unittest

import blc
import observe565 as f
from fold552 import BITS
from sieve561 import lc, rank


class Exclusions(unittest.TestCase):
    def test_examples(self):
        D = ((0, 0),)
        bare = lc.lam(2, lc.app(0, lc.lam(1, lc.app(1, 0, 2)), (1,)))
        erasers = lc.lam(2, lc.app(0, lc.lam(1, lc.app(1, 0, (3,))), 0))
        fast = lc.lam(1, (0, lc.lam(2, lc.app(1, (1,), 2, 0))))
        for x, r, rule in [(bare, 119706375, "bare"), (erasers, 119724922, "erasers"),
                           (fast, 119737765, "fast")]:
            u = D, x
            self.assertEqual(len(blc.encode(u)), 40)
            self.assertEqual(rank(u), r)
            self.assertEqual(f.classify(u), rule)
        self.assertTrue(f.fast((D, erasers), True))
        self.assertFalse(f.fast((D, erasers)))
        self.assertTrue(f.fast((D, fast)))
        self.assertFalse(f.fast((D, fast), True))
        self.assertEqual(lc.nf(((D, fast), lc.Z)), lc.I)
        self.assertIsNone(f.misses_i((D, fast)))

    def test_controls(self):
        self.assertEqual(f.generic(lc.I), "fixed-head")
        self.assertIsNone(f.generic(blc.parse(BITS)))
        for u in (blc.parse(BITS), lc.I):
            self.assertIsNone(f.misses_i(u))
            self.assertIsNone(f.misses_k(u))
        # C0 and I have an unguarded bare body, including a literal identity.
        self.assertTrue(f.naked(lc.Z))
        self.assertTrue(f.naked(lc.I))
        self.assertFalse(f.naked(lc.church(1)))
        self.assertFalse(f.fast(lc.I))
        self.assertIsNone(f.gap(blc.parse(BITS)))
        self.assertIsNone(f.classify(blc.parse(BITS)))
        # A constant identity exposes its argument with no pending arguments.
        always_i = (lc.I,)
        self.assertFalse(f.flow(always_i, 1, 3, "z", 0))
        self.assertTrue(f.flow(always_i, 1, 3, "z", 1))
        self.assertFalse(f.flow(always_i, 1, 3, "z", 1, budget=0))
        # λn.n (λa.a) always gives I, including on the abstract suffix.
        self.assertFalse(f.flow(((0, lc.I),), 2, 2, "z", 0))
        self.assertFalse(f.flow((lc.lam(8, 0),), 1, 2, "ooooooo", None))

    def test_replay(self):
        with (f.BASE / "choice561" / "remaining.csv").open() as source:
            rows = list(csv.DictReader(source))
        with (f.BASE / "choice565" / "decisions.csv").open() as source:
            saved = list(csv.DictReader(source))
        self.assertEqual(len(rows), len(saved))
        self.assertEqual(Counter(r["bits"] for r in rows), {"40": 131, "41": 370})
        for row, record in zip(rows, saved):
            code = record.pop("proof")
            self.assertEqual(row, record)
            t = blc.parse(row["program"])
            self.assertEqual(rank(t), int(row["rank"]))
            self.assertEqual(code, f.classify(t, True) or "open")
            if code == "open":
                self.assertEqual(row["bits"], "41")
            # Direct checks do not use the abstract evaluator.
            for n in (0, 1, 2, 3, 5, 9):
                args = [lc.church(n), "z"]
                if code == "fast":
                    args.append("y")
                if code.startswith("strict-"):
                    args = [lc.church(n)] + ["o"]*7
                result = f.head(t, *args, limit=500)
                if result is None:
                    continue
                if code.startswith(("guarded", "flow", "exchange")):
                    self.fail((row, n, result))
                if code.startswith(("bare", "erasers", "fast", "identity")):
                    self.assertNotEqual(result, ("z", 0))
                if code.startswith("arity-"):
                    k = int(code.split("-")[-1])
                    if n > 8:
                        self.assertNotEqual(result, ("z", k))
                if code.startswith("strict-") and n >= int(code.split("-")[-1]):
                    self.assertEqual(result[0], "o")
        with (f.BASE / "choice565" / "remaining.csv").open() as source:
            remaining = list(csv.DictReader(source))
        with (f.BASE / "choice565" / "decisions.csv").open() as source:
            self.assertEqual(remaining,
                             [r for r in csv.DictReader(source) if r.pop("proof") == "open"])
        self.assertEqual(len(remaining), 7)


if __name__ == "__main__":
    unittest.main()
