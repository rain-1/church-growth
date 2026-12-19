"""Small independent checks of the rank stream, logic and large first failure."""

import csv
import gzip
import os
import random
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import blc
import clock44
import dag38
import delay40
import lists44
import numerals
import ranges
import rank44
import retry44
from arithmetic import KM, D, K, M, diagonal, it
from census40 import out, rows


class Native(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.exe = Path(cls.tmp.name) / "scan44"
        subprocess.run(["g++", "-std=c++17", "-O2", "scan44.cpp", "-o", cls.exe], check=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def compare(self, n, a, b):
        cmd = [self.exe, str(n), str(a), str(b)]
        lines = (
            subprocess.check_output(cmd, env=dict(os.environ, SHOW_TERMS="1")).decode().splitlines()
        )
        self.assertEqual(len(lines), b - a)
        for f, line in zip(ranges.terms(n, a, b), lines, strict=True):
            bits, c = line.split()
            self.assertEqual(blc.encode(f), bits)
            if 1 <= int(c) <= 8:
                self.assertIs(numerals.concrete(f, int(c) - 1), False)
            elif int(c) == 9:
                for i in range(4):
                    self.assertIsNot(numerals.concrete(f, i, 500), False)

    def test_order(self):
        for size in range(4, 22):
            self.compare(size, 0, ranges.size(size))
        rng = random.Random(44)
        for n in range(41, 45):
            total = ranges.size(n)
            for a in [0, total - 200, *(rng.randrange(total - 200) for _ in range(10))]:
                self.compare(n, a, a + 200)

    def test_shard(self):
        # Exercise all native stages at a rank that was open at 40 bits.
        a = 110989000
        cmd = [self.exe, "40", str(a), str(a + 2000)]
        data = subprocess.check_output(cmd)
        for extra in ({}, {"FLOW": "1"}):
            data = subprocess.check_output(
                cmd, input=data, env=dict(os.environ, REFINE="1", **extra)
            )
        self.assertEqual(data[85], 0)
        self.assertEqual(len(data), 2000)
        with gzip.open(out(40) / "strict.bin.gz") as f:
            f.seek(a)
            old = f.read(len(data))
        labels = {int(i): t for i, t, *_ in list(rows(out(40) / "labels.csv"))[1:]}
        for v, w in zip(data, old, strict=True):
            if v:
                self.assertIn(labels[w], ["open", "yes" if v in (9, 10) else "no"])


class Mathematics(unittest.TestCase):
    def test_witness(self):
        self.assertEqual(clock44.witness(clock44.SQUARE), 122)
        self.assertEqual(
            ranges.lookup(blc.encode(clock44.SQUARE)), (731227232, "no", "nondivisor", "122")
        )
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(16000)
            f = blc.parse(ranges.program(42, 388154032))
            for i in range(63):
                self.assertEqual(dag38.classify(f, i, max(64, i * i + 1)), "+" if i < 62 else "-")
            for i in range(123):
                self.assertEqual(
                    dag38.classify(clock44.SQUARE, i, max(64, i * i + 1)), "+" if i < 122 else "-"
                )
        finally:
            sys.setrecursionlimit(old)
        self.assertEqual(dag38.classify(clock44.POWER, 0), "-")
        self.assertEqual(dag38.classify(clock44.POWER, 1), "+")

    def test_later_pump(self):
        bits = "0001010110000110000110100011010"
        self.assertEqual(retry44.search(bits), ("no", "later-pump", "3"))
        for n in range(3):
            self.assertEqual(dag38.classify(blc.parse(bits), n, 512), "+")

    def test_gap(self):
        gaps = []
        for i in range(2, 20001):
            a = clock44.numeric(i)
            b = clock44.numeric(i, 0, 1)
            t = delay40.period(i, i)
            self.assertEqual(b and not a, t >= 8 and t & (t - 1) == 0)
            self.assertTrue(b or not a)
            if a != b:
                gaps.append(i)
        self.assertEqual(gaps[0], 12602)
        (lo, hi), (a, b) = clock44.bounds(31)
        self.assertTrue(0.00901009409086 < lo < hi < 0.00901009409088)
        self.assertTrue(0.00003616113624 < a < b < 0.00003616113626)

    def test_rules(self):
        for size in (39, 40):
            for i, rule in [(3, lists44), (4, rank44)]:
                cases = list(rows(out(size) / f"round{i}.csv"))[1:]
                self.assertTrue(cases)
                for r, j, b, t, name, k, _ in cases:
                    self.assertEqual(rule.certify(b), (t, name, k))
                    self.assertEqual(ranges.lookup(b), (int(r), t, name, k))
                    for n in range(4):
                        self.assertNotEqual(dag38.classify(blc.parse(b), n, 64), "-")
            for _, _, b, t, _, k, _ in list(rows(out(size) / "resolutions.csv"))[1:]:
                if t == "no" and int(k) >= 2:
                    import tier35

                    g = tier35.simplify(blc.parse(b))
                    self.assertFalse(lists44.decide(g) or rank44.decide(g), b)

    def test_independent_lengths(self):
        for length in (2, 4, 6):
            body = 0
            for _ in range(length):
                body = body, 1
            for seed in (M, KM):
                tower = it(diagonal(body), seed)
                for f in [(tower, tower), ((tower, K), M), ((tower, D), M)]:
                    self.assertTrue(lists44.decide((f,)))
                    for n in range(2, 6):
                        self.assertEqual(dag38.classify((f,), n, 64), "+")


class Ledger(unittest.TestCase):
    def test_ledgers(self):
        for n in range(41, 45):
            folder = out(n)
            with (folder / "summary.csv").open() as f:
                counts = next(csv.DictReader(f))
            self.assertEqual(int(counts["programs"]), ranges.size(n))
            self.assertEqual(sum(int(counts[s]) for s in ["yes", "no", "open"]), ranges.size(n))
            with (folder / "frontier.csv").open() as f:
                todo = list(csv.DictReader(f))
            self.assertEqual(len(todo), int(counts["open"]))
            expected = iter(int(row["rank"]) for row in todo)
            with (folder / "labels.csv").open() as f:
                labels = list(csv.DictReader(f))
            table = bytearray([255] * 256)
            for row in labels:
                table[int(row["byte"])] = {"yes": 1, "no": 2, "open": 0}[row["always"]]
            yes = no = 0
            offset = 0
            import re

            with gzip.open(folder / "strict.bin.gz") as f:
                while data := f.read(1 << 22):
                    for match in re.finditer(b"\\x00", data):
                        self.assertEqual(next(expected), offset + match.start())
                    outcomes = data.translate(table)
                    yes += outcomes.count(1)
                    no += outcomes.count(2)
                    offset += len(data)
            self.assertEqual((yes, no), (int(counts["yes"]), int(counts["no"])))
            self.assertIsNone(next(expected, None))
            self.assertEqual(offset, ranges.size(n))
            for row in todo[::101]:
                self.assertEqual(ranges.rank(row["program"]), int(row["rank"]))
