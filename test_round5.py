"""Independent controls and examples for the fifth frontier pass."""

import csv
import gzip
import sys
import unittest
from collections import Counter

import blc
import blocks44
import dag38
import forget44
import frontier44
import head36
import numerals
import pairs44
import round5
import tier35
from arithmetic import KM, D, M, diagonal, it
from census40 import out
from symbolic import I


class Examples(unittest.TestCase):
    def test_shortest(self):
        results = round5.read()
        for b, verdict in [
            (blc.encode(blocks44.A), ("no", "clock-257", 4)),
            (blc.encode(blocks44.B), ("no", "clock-257", 4)),
            ("000101011000000110110001100110000110110", ("yes", "descending", 2)),
            ("000101100101100000000101110111000101010", ("yes", "wrappers", 2)),
            ("0000000101011110000001100011100011000110", ("yes", "erase-last", 2)),
            ("0001010110000001010110110110100011000110", ("yes", "pairs", 2)),
        ]:
            self.assertEqual(results[b][1:], verdict)
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(10000)
            for paired, f, depth in [(True, blocks44.A, 252), (False, blocks44.B, 255)]:
                self.assertEqual([dag38.classify(f, n, 32) for n in range(4)], ["+"] * 4)
                for n in (2, 3):
                    self.assertEqual(blocks44.result(n, paired)[0], 0)
                self.assertEqual(blocks44.result(4, paired), (depth, 16))
                self.assertEqual(dag38.classify(f, 4, 257, 12, 400000), "-")
        finally:
            sys.setrecursionlimit(old)

    def test_early(self):
        bits = "00000101010111000011000011101000111011010"
        self.assertEqual(frontier44.early(blc.parse(bits)), ("yes", "early-4-2", 4))
        # I is extensionally C1 when supplied two arguments, but not a numeral.
        for mode in (1, 2):
            self.assertEqual(dag38.classify((I,), 3, 4, 2, observe=mode), "-")

    def test_growing_operand(self):
        step = diagonal(((1, 1), (1,)))
        f = ((step, step), I)
        self.assertIsNone(head36.pump(f))
        self.assertEqual(forget44.prove(f, 0), "forget")
        # A declining stack of operands must not be pumped.
        for n in range(6):
            self.assertIsNone(forget44.prove(I, n))

    def test_last_steps(self):
        positive = blc.parse("00000101010111011000000110110011010000010")
        self.assertEqual(frontier44.suffix(positive), ("yes", "suffix", 4))
        negative = blc.parse("00010101010101010110101010100000110101010")
        for i in range(8):
            self.assertEqual(dag38.classify(negative, i, 6, 2, 1400, 3), "+" if i < 2 else "-")
        # Self-application preserves numerals but needs information about the seed.
        f = (it(D, M),)
        self.assertEqual(dag38.classify(f, 5, 4, 2, 1400, 3), "?")

    def test_opaque_controls(self):
        import ranges

        for n in range(4, 21):
            for f in ranges.terms(n, 0, ranges.size(n)):
                for i in (4, 5):
                    outcome = dag38.classify(f, i, 4, 2, 500, 3)
                    if outcome != "?":
                        self.assertIsNot(numerals.concrete(f, i, 400), outcome == "-", (f, i))

    def test_pairs(self):
        for length in (2, 4, 6):
            body = 0
            for _ in range(length):
                body = (body, 1)
            tower = it(diagonal((body, 0)), KM)
            f = ((tower, KM),)
            self.assertEqual(pairs44.decide(f), "pairs")
            for n in (2, 3, 4):
                self.assertEqual(dag38.classify(f, n, 20), "+")
        self.assertFalse(pairs44.constructor(diagonal((0, 0)), False, False))


class Controls(unittest.TestCase):
    def test_old_rejections(self):
        for n in (39, 40):
            with (out(n) / "resolutions.csv").open() as stream:
                for row in csv.DictReader(stream):
                    if row["always"] == "no" and int(row["input"]) >= 2:
                        g = tier35.simplify(blc.parse(row["program"]))
                        self.assertFalse(pairs44.decide(g), row)

    def test_new_verdicts(self):
        for b, (_, t, r, k) in round5.read().items():
            f = blc.parse(b)
            if t == "yes":
                for n in range(7):
                    self.assertIsNot(numerals.concrete(f, n, 600), False, (b, n))
                    self.assertNotEqual(dag38.classify(f, n, 12, 12, 1000), "-", (b, n))
            else:
                self.assertIsNot(numerals.concrete(f, k, 450), True, (b, k))
                if k >= 2:
                    self.assertFalse(pairs44.decide(f), b)

    def test_ordered_list(self):
        import csv

        with (round5.LEDGER.parent / "remaining44.csv").open() as stream:
            for saved, calculated in zip(csv.reader(stream), round5.remaining(), strict=True):
                self.assertEqual(saved, list(map(str, calculated)))

    def test_reducts(self):
        remaining = set(frontier44.cases())
        d = round5.read()
        self.assertTrue(remaining.isdisjoint(d))
        count = Counter()
        for n in range(41, 45):
            with gzip.open(out(n) / "proofs.csv.gz", "rt") as stream:
                for row in csv.DictReader(stream):
                    if row["phase"] != "round5":
                        continue
                    b = row["reduct"]
                    self.assertEqual(
                        d[b], (row["source"], row["always"], row["proof"], int(row["input"]))
                    )
                    count[b] += 1
        self.assertTrue(count)
        self.assertEqual(set(count.values()), {1})
