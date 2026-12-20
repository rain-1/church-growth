"""Cross-check the argument orders, induction certificate and census."""

import csv
import gzip
import sys
import unittest
from collections import Counter

import blc
import coupled41 as cp
import dag38
import numerals
import packets41 as pk
import ranges
import round5
import round6
import round10
import round15
from arithmetic import KM, M, it
from balance41 import same
from census40 import out
from test_round11 import case


class Mathematics(unittest.TestCase):
    def test_orders(self):
        for i, order, rule, k in [
            (100, (0, 1, 2), "odd", 3),
            (101, (0, 2, 1), "coupled", 4),
            (102, (1, 0, 2), "triple", 2),
        ]:
            step = pk.packet(*order)
            self.assertEqual(case(i), (((it((step,), M), M), M),))
            # Apply the captured T to two fresh variables.
            x, a, b = 0, 5, 6
            self.assertTrue(
                same(
                    ((step[1], a), b), [((b, a), x), ((b, x), a), ((a, b), x)][i - 100]
                )
            )
            self.assertEqual(
                round15.new_rules(case(i))[:3],
                ("yes" if i == 102 else "no", "packet-" + rule, k),
            )
            for n in (0, 1):
                self.assertTrue(round6.point(case(i), n))
        self.assertEqual(pk.decide(case(252)), ("no", "packet-four", 3, ()))
        self.assertEqual(pk.decide(case(253)), ("no", "packet-triple", 3, ()))

    def test_boundaries(self):
        odd = (pk.packet(0, 1, 2),)
        triple = (pk.packet(1, 0, 2),)
        fixed = (pk.packet(0, 1, 3),)
        self.assertIsNone(pk.decide((it(odd, KM),)))  # only two steps at three
        self.assertIsNone(pk.decide(((it(triple, M), M),)))
        self.assertIsNone(pk.decide((it(fixed, M),)))
        self.assertIsNone(pk.decide((it(fixed, KM, (M, (M, ((0,),)))),)))
        self.assertIsNone(pk.decide((it((pk.packet(0, 0, 2),), M),)))
        self.assertFalse(round15.proves(case(101), "no", "packet-coupled", 4, (4, 511)))
        self.assertFalse(round15.proves(case(100), "no", "packet-odd", 2, ()))

    def test_offsets(self):
        base, rows = cp.certificate()
        self.assertEqual(base, 4)
        self.assertEqual(
            dict(rows), {(0, 512): None, (0, 513): 512, (511, 0): -1, (512, 0): None}
        )
        # Fresh finite calculations beyond the induction base.
        step = cp.finite()
        for i in range(1, 525):
            for j in (1, 2, 3):
                for power in (False, True):
                    step(i, j, power)
        for t in range(4, 11):
            for (u, v), answer in rows:
                for power in (False, True):
                    self.assertEqual(
                        step(t + u, t + v, power), 0 if answer is None else t + answer
                    )
        with self.assertRaises(cp.Outside):
            cp.induct(step, 3, 512)
        # A period-three orbit cannot certify an arbitrary even power.
        with self.assertRaises(cp.Outside):
            cp.turn(lambda a, b, p: (b + 1) % 3, 0, 0, None, 65536)
        for k in range(1, 10):
            self.assertEqual(
                cp.turn(lambda a, b, p: (b + 1) % 3, 0, 0, k, 65536), k % 3
            )

    def test_replay(self):
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(3000)
            data = round15.rows()
            round10.verify(data, round15.proves)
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
        rows = {r["source"]: r for r in round15.rows()}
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
        d = round6.resolved(round15.rows())
        seen = Counter()
        for n in range(41, 45):
            with gzip.open(out(n) / "proofs.csv.gz", "rt") as stream:
                for row in csv.DictReader(stream):
                    if row["phase"] != "round15":
                        continue
                    b = row["reduct"]
                    self.assertEqual(
                        d[b],
                        (row["source"], row["always"], row["proof"], int(row["input"])),
                    )
                    seen[b] += 1
        self.assertEqual(seen, Counter(dict.fromkeys(d, 1)))
        self.assertTrue(d.keys().isdisjoint(row[1] for row in round5.remaining()))
        with round15.LEDGER.with_name("cases41.csv").open() as stream:
            cases = list(csv.DictReader(stream))
        self.assertEqual(
            [cases[i]["proof"] for i in (100, 101, 102, 252, 253)],
            [
                "packet-odd",
                "packet-coupled",
                "packet-triple",
                "packet-four",
                "packet-triple",
            ],
        )
