import csv
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
import unittest

from atlas import numeral
from blocks_bound import named
import contracts667 as c
from normal_size import trees, closures, Limit
import square670 as s


def read(path):
    with Path(path).open() as f:
        return list(csv.DictReader(f))


class Square(unittest.TestCase):
    def test_exact_orbits(self):
        from test_feedback_ladder import normal
        rows = {i: t for n, i, _, t, *_ in self.inputs if n == 32}
        k = named(r"\a\b.a")
        h = named(r"\a\c.c (a c)")
        v = named(r"\b\c.c b (\d.c)")
        for n in range(3, 7):
            m = numeral(n)
            x, y = m, (k, m)
            for _ in range(n - 1):
                x = h, x
            for _ in range(n):
                y = v, y
            self.assertEqual(normal((rows[287], m)), normal(x))
            self.assertEqual(normal((rows[313], m)), normal(y))
            # q M with n-1 copies of (M K), then a fresh b K.
            p = 1, m
            for _ in range(n - 1):
                p = p, normal((m, k))
            self.assertEqual(normal((rows[116], m)), (((p, (0, k)),),))
        for n in range(1, 4):
            # X_n b c = b (lambda d. c (...)), with n^n q's at the bottom.
            body = 0
            for _ in range(n**n):
                body = n + 1, body
            for _ in range(n):
                body = ((1, body),)
            self.assertEqual(normal((rows[23], numeral(n))), ((body,),))

    @classmethod
    def setUpClass(cls):
        cls.ledger = read(s.OUT / "ledger.csv")
        cls.inputs = list(s.rows())

    def test_partition(self):
        claims = s.notes()
        self.assertEqual(len(claims), 185)
        self.assertEqual(len(self.ledger), 427)
        self.assertEqual(len(self.inputs), 427)
        for (n, i, b, _, _, domain), r in zip(self.inputs, self.ledger):
            self.assertEqual((n, i, b, domain),
                             (int(r["bits"]), int(r["row"]), r["program"], r["archived_domain"]))
            if r["method"] == "handwritten":
                self.assertEqual(claims.pop((n, i)), (r["result"], r["note"]))
        self.assertFalse(claims)
        self.assertEqual(Counter(r["result"] for r in self.ledger),
                         {"primitive": 356, "below-square": 5, "excluded": 66})

    def test_rivals(self):
        rows = read(s.OUT / "rivals.csv")
        self.assertEqual(len({r["program"] for r in rows}), 79)
        self.assertEqual(Counter(r["bits"] for r in rows), {"31": 25, "32": 54})
        self.assertEqual({r["program"] for r in rows if r["note"] == "657"},
                         {r["program"] for r in read(s.BASE) if r["status"] == "below-square"})

    def test_census(self):
        first = read("results/size652/coverage.csv")
        race = read("results/size652/race32.csv")
        transfer = read("results/size666/transfer.csv")
        total = excluded = 0
        for line in first:
            n = int(line.pop("bits"))
            count = sum(map(int, line.values()))
            total += count
            if n < 31:
                continue
            closed = [r for r in race if len(r["program"]) == n and r["status"] != "open"]
            new = [r for r in transfer + self.ledger if len(r["program"]) == n]
            queue = {r["program"] for r in race if len(r["program"]) == n}
            self.assertEqual(len(queue), int(line["open"]))
            self.assertEqual(len(closed + new), len(queue))
            self.assertEqual({r["program"] for r in closed + new}, queue)
            failed = (int(line["excluded"]) + sum(r["status"] == "excluded" for r in closed)
                      + sum(r["result"] == "excluded" for r in new))
            self.assertEqual((count, failed), {31: (522913, 1474), 32: (978447, 3672)}[n])
            excluded += failed
        self.assertEqual(total, 2148823)
        self.assertEqual(total - excluded - (647463 - 645630), 2141844)

    def test_rules(self):
        self.assertEqual(c.ranked(named(r"\m.m (\a\b.a (b a))")), "descending-pairs")
        self.assertEqual(c.ranked(named(r"\m.m (\a\b.a a (b b))")), "collision")
        self.assertIsNone(c.ranked(named(r"\m.m (\a\b.a (b b))")))
        self.assertFalse(c.exposed(named(r"\m.m (\a\b.K (a a) (b b))")))
        self.assertTrue(c.prove(named(r"\m.m (\x.x)")))
        self.assertFalse(c.prove(named(r"\m.m (\x.x)"), limit=0))
        self.assertFalse(c.prove(named(r"\m.D D")))

    def test_stack(self):
        for term in (r"\m.m (m (\a\b.m (m (\c.a (c b)))))",
                     r"\m.m (m (\a\b\c.m (m (a (c b)))))"):
            self.assertEqual(c.rule(named(term)), "stack-reset")
        self.assertFalse(c.reset_stack(named(r"\m.m (\a\b\c.m (a (b c)))")))
        for n, i, _, t, g, _ in self.inputs:
            if (n, i) in ((31, 27), (32, 25)):
                self.assertEqual(c.rule(g), "stack-reset")
                for x in (2, 3):
                    self.assertEqual(trees((t, numeral(x))).bits, closures((t, numeral(x))).bits)
        def weight(t):
            return sum(3**i for i in t)

        @cache
        def apply(a, b, copies):
            if not a:
                return ()
            i, tail = a[0], a[1:]
            v = b
            for _ in range(copies):
                self.assertLess(weight(v) + weight(tail), weight(a) + weight(b))
                v = apply(v, tail, copies)
                v = (i-1,) + v if i > 1 else ()
            self.assertEqual(v, tuple(range(i-1, 0, -1)))
            return v

        stacks = [t for d in range(3) for t in product(range(1, 5), repeat=d)]
        for a, b, k in product(stacks, stacks, range(2, 6)):
            apply(a, b, k)
        t, = [t for n, i, _, t, *_ in self.inputs if (n, i) == (32, 25)]
        self.assertEqual([trees((t, numeral(x))).bits for x in (2, 3)], [158, 3077366])

    def test_spot_checks(self):
        # Timeouts are skipped, never interpreted as an answer.
        checked = 0
        for (_, _, _, t, *_), r in zip(self.inputs, self.ledger):
            if r["result"] == "excluded":
                continue
            for x in (1, 2):
                u = t, numeral(x)
                try:
                    left, right = trees(u, 7000), closures(u, 7000)
                except (Limit, RecursionError):
                    continue
                self.assertEqual(left.bits, right.bits, (r, x))
                checked += 1
        self.assertGreater(checked, 500)


if __name__ == "__main__":
    unittest.main()
