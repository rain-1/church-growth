"""Source proofs, negative controls and census publication."""

import csv
import gzip
import sys
import unittest
from collections import Counter

import blc
import dag38
import head_models
import head_stack
import numerals
import origin41
import ranges
import round5
import round6
import round10
import round17
from arithmetic import D, I, M, Z, diagonal
from atlas import numeral
from blocks41 import family, staircase
from census40 import out


class Source(unittest.TestCase):
    def test_demand(self):
        omega = D, D
        self.assertIn(omega, origin41.cores((((omega, 0),),)))
        self.assertTrue(origin41.divergent(omega))
        # Erasable operands, and a lambda in function position.
        self.assertNotIn(omega, origin41.cores(((I,), omega)))
        self.assertNotIn(omega, origin41.cores(((((0, omega),),), I)))
        self.assertFalse(list(origin41.cores(((0, 0),))))
        self.assertIsNone(head_stack.weight((I, I)))
        self.assertIsNone(origin41.divergent((I, I)))

    def test_certificate(self):
        b, h = next(
            (b, h) for b, h in origin41.hints().items() if h["rule"] == "algebra"
        )
        self.assertTrue(head_models.algebra(b, h))
        self.assertFalse(head_models.algebra(b, dict(h, labels=[])))
        self.assertFalse(
            round17.proves(
                I, "no", "source-weight", 0, (int("1" + blc.encode((D, D)), 2),)
            )
        )

    def test_powers(self):
        self.assertFalse(origin41.positive(Z))
        self.assertFalse(origin41.positive(I))
        self.assertTrue(origin41.positive(numeral(3)))
        self.assertFalse(origin41.large(numeral(1)))
        self.assertTrue(origin41.large((numeral(3), numeral(4))))
        self.assertFalse(origin41.powers(diagonal(((1, I), 0))))
        for k in range(1, 5):
            body = ((1, I), 0)
            for _ in range(k):
                body = 1, body
            a = diagonal(body)
            self.assertTrue(origin41.powers((a, a)))
            for n in range(3):
                self.assertIsNot(numerals.concrete(a, n), False)

    def test_staircase(self):
        for a in [diagonal(((0, 1), 1)), diagonal((1, (0, 1)))]:
            u = M, a
            x = (u, M), u
            self.assertFalse(staircase(u, a))
            self.assertFalse(staircase((u, I), a))
            self.assertTrue(staircase((x, x), a))
            self.assertEqual(family((((x, x), M),)), "staircase")
            self.assertFalse(family(((x, I),)))
            self.assertFalse(family((((u, u), M),)))

    def test_replay(self):
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(3000)
            data = round17.rows()
            round10.verify(data, round17.proves)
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
        rows = {r["source"]: r for r in round17.rows()}
        for n in (41, 43, 44):
            with (out(n) / "by_rank.csv").open() as f:
                entries = {int(r["rank"]): r for r in csv.DictReader(f)}
            found = set()
            for b, row in rows.items():
                if len(b) == n and (rank := ranges.rank(b)) in entries:
                    detail = entries[rank]
                    expected = (rank, row["always"], row["proof"], row["input"])
                    self.assertEqual(
                        (rank, detail["always"], detail["proof"], detail["input"]),
                        expected,
                    )
                    if not found:
                        self.assertEqual(ranges.lookup(b), expected)
                    found.add(row["always"])
            self.assertTrue(found)

    def test_wrong_shapes(self):
        from normal_size import trees

        # These rejected programs have defined output sizes at the witness.
        for rank, n, bits in [
            (157794540, 0, 4),
            (157799251, 0, 4),
            (163144995, 0, 4),
            (221813570, 1, 17),
            (224118033, 1, 13),
            (224259471, 1, 13),
        ]:
            b = ranges.program(41, rank)
            self.assertEqual(ranges.lookup(b), (rank, "no", "source-shape", str(n)))
            self.assertEqual(trees((blc.parse(b), numeral(n))).bits, bits)

    def test_reducts(self):
        d = round6.resolved(round17.rows())
        seen = Counter()
        for n in range(41, 45):
            with gzip.open(out(n) / "proofs.csv.gz", "rt") as stream:
                for row in csv.DictReader(stream):
                    if row["phase"] != "round17":
                        continue
                    b = row["reduct"]
                    self.assertEqual(
                        d[b],
                        (row["source"], row["always"], row["proof"], int(row["input"])),
                    )
                    seen[b] += 1
        self.assertEqual(seen, Counter(dict.fromkeys(d, 1)))
        self.assertTrue(d.keys().isdisjoint(row[1] for row in round5.remaining()))
        with round17.LEDGER.with_name("cases41.csv").open() as stream:
            cases = list(csv.DictReader(stream))
        self.assertEqual(Counter(r["always"] for r in cases), Counter(yes=221, no=138))
