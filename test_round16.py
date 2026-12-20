"""Cross-check the simultaneous induction, table equations and the frontier."""

import csv
import gzip
import sys
import unittest
from collections import Counter

import blc
import dag38
import numerals
import oddloop41 as odd
import ranges
import returns41 as rt
import round5
import round6
import round10
import round16
from arithmetic import I, K, M, R, it
from balance41 import same, split
from census40 import out
from test_round11 import case


class Mathematics(unittest.TestCase):
    def test_spike(self):
        from atlas import numeral

        for i in [126, 140, 169, 174]:
            for n in (0, 1):
                self.assertTrue(
                    same((case(i), numeral(n)), numeral(0 if i in (126, 140) else n))
                )
        for i in (169, 174):
            for n in range(5):
                self.assertEqual(
                    dag38.classify(case(i), n, 300, 12, 100000, 2, read_index=True),
                    256 if i == 174 and n == 4 else n,
                )
        self.assertEqual(
            dag38.classify(case(174), 4, 256, 12, 100000, 2, read_index=True), "?"
        )

    def test_examples(self):
        for i, name in {
            117: "copies",
            126: "surplus",
            140: "mirror",
            169: "peel",
            174: "neighbours",
            251: "consume",
            268: "history",
        }.items():
            self.assertEqual(round16.new_rules(case(i))[:2], ("yes", "return-" + name))
        self.assertFalse(rt.counters([M], (0, K), M, [I]))
        self.assertFalse(rt.counters([(M, M)], ((0, K), K), M, [I]))
        self.assertFalse(rt.counters([M], (0, 1), (M, K), []))
        self.assertEqual(rt.counters([M], (0, 1), (M, K), [M]), "consume")
        self.assertFalse(rt.diagonal(R[0], M, [I]))
        self.assertFalse(rt.history(case(276)))

    def test_feedback(self):
        for i, depth in {250: 9, 265: 25, 266: 26, 282: 26, 350: 109}.items():
            self.assertEqual(
                odd.run(next(split(case(i)[0]))), ("P", odd.Height(depth, False))
            )
            self.assertTrue(odd.reject(case(i)))
        self.assertFalse(odd.reject(case(268)))
        with self.assertRaises(odd.Outside):
            odd.Height(1, False).down()
        x = ("P", odd.Height(3))
        with self.assertRaises(odd.Outside):
            odd.action(x, x)
        self.assertEqual(odd.action(x, x, True)[0], "N")

    def test_runs(self):
        g = case(276)
        (_, y, seed), _ = next(split(g[0]))
        self.assertEqual(round16.new_rules(g), ("yes", "return-runs", 2, ()))
        self.assertFalse(round16.proves(g, "no", "return-stride", 14, (16, 6, 29)))
        # Check the step on an open state, preserving its captured operator.
        self.assertTrue(same((y[0][0][1], 3), (0, (R, 3))))
        self.assertFalse(list(rt.towers((it((y,), seed, (M, M)),))))
        self.assertFalse(
            list(rt.towers((it(((((0, ((2, ((0, 1),)),)), 0), 1),), seed),)))
        )
        self.assertEqual(list(rt.towers((it((y,), (M, M), (M, M)),))), [("runs", 2)])
        # T_C2 twice on an open seed produces two copies of the previous
        # run. Flattening the two layers would give the wrong term.
        from atlas import numeral
        from symbolic import replace

        op = replace(y[0][0][1], numeral(2))
        u = (op, 3)
        self.assertTrue(same(((op, u), 4), ((4, u), u)))
        self.assertFalse(same(((op, u), 4), ((((4, 3), 3), 3), 3)))

    def test_history(self):
        # Direct finite tables of H_i H_j on exact example iteration counts.
        for n in range(2, 10):
            table = [[0]]

            def run(i, j, n=n, table=table):
                for _ in range(n):
                    j = table[i][j]
                return j

            def entry(i, j):
                if i == 0:
                    return j
                x = run(j, 0)
                for k in range(1, i):
                    x = run(x, k)
                return x

            for k in range(1, 31):
                table.append([entry(k, j) for j in range(k)])
                for i in range(k + 1):
                    table[i].append(entry(i, k))
            for i in range(3, 31):
                a, b = ((i - 1, 1), (2, 0), (1, i - 1), (0, 2))[i % 4]
                if n % 2 and i >= 7:
                    a = b = i - 1 if i % 2 == 0 else 0
                self.assertEqual(
                    table[i], [a if j == 0 or j % 2 else b for j in range(31)]
                )

    def test_words(self):
        for i, rule in [(304, "loop"), (305, "last")]:
            g = case(i)
            self.assertEqual(rt.forced(g), rule)
            step = g[0][0][1]
            # Use two symbolic levels instead of expanding a Church clock.
            op = step[0][0][1]
            self.assertTrue(
                same((((op, 1), 2), 3), ((3, 2), 1) if i == 304 else ((3, 1), 2))
            )
            self.assertEqual(rt.forced(((g[0], M),)), rule if i == 304 else None)
        self.assertIsNone(rt.forced(case(117)))

    def test_replay(self):
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(3000)
            data = round16.rows()
            round10.verify(data, round16.proves)
            for row in data:
                g = blc.parse(row["reduct"])
                if row["always"] == "no":
                    k = int(row["input"])
                    self.assertIsNot(numerals.concrete(g, k, 800), True, row)
                    self.assertNotEqual(dag38.classify(g, k, 16, 12, 1400, 2), "+", row)
                else:
                    for n in range(8):
                        self.assertIsNot(numerals.concrete(g, n, 600), False, row)
                        self.assertNotEqual(
                            dag38.classify(g, n, 12, 12, 1200, 2), "-", row
                        )
        finally:
            sys.setrecursionlimit(old)


class Publication(unittest.TestCase):
    def test_details(self):
        rows = {r["source"]: r for r in round16.rows()}
        with (out(44) / "by_rank.csv").open() as f:
            entries = {int(r["rank"]): r for r in csv.DictReader(f)}
        found = set()
        for b, row in rows.items():
            if len(b) == 44 and (rank := ranges.rank(b)) in entries:
                expected = (rank, row["always"], row["proof"], row["input"])
                detail = entries[rank]
                self.assertEqual(
                    (rank, detail["always"], detail["proof"], detail["input"]), expected
                )
                found.add(row["always"])
        self.assertEqual(found, {"yes", "no"})
        rank = min(entries)
        row = entries[rank]
        self.assertEqual(
            ranges.lookup(ranges.program(44, rank)),
            (rank, row["always"], row["proof"], row["input"]),
        )

    def test_reducts(self):
        d = round6.resolved(round16.rows())
        seen = Counter()
        for n in range(41, 45):
            with gzip.open(out(n) / "proofs.csv.gz", "rt") as stream:
                for row in csv.DictReader(stream):
                    if row["phase"] != "round16":
                        continue
                    b = row["reduct"]
                    self.assertEqual(
                        d[b],
                        (row["source"], row["always"], row["proof"], int(row["input"])),
                    )
                    seen[b] += 1
        self.assertEqual(seen, Counter(dict.fromkeys(d, 1)))
        self.assertTrue(d.keys().isdisjoint(row[1] for row in round5.remaining()))
        with round16.LEDGER.with_name("cases41.csv").open() as stream:
            cases = list(csv.DictReader(stream))
        self.assertEqual(Counter(r["always"] for r in cases), Counter(yes=221, no=138))
