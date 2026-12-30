"""Independent finite controls for the tail upper bounds of note 497."""
from pathlib import Path
import random
import subprocess
import tempfile
import unittest

import blc
import ranges
from ait_replay import output
from screen37 import simplify


class Widen(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.temp.cleanup)
        cls.binary = Path(cls.temp.name) / "widen497"
        subprocess.run(["g++", "-std=c++17", "-O3", "widen497.cpp", "-o", cls.binary],
                       check=True)

    def labels(self, terms, mode):
        data = ["rank,program,reduct"]
        for i, t in enumerate(terms):
            data.append(f"{i},{blc.encode(t)},{blc.encode(simplify(t))}")
        run = subprocess.run([self.binary, str(mode)], input="\n".join(data)+"\n",
                             text=True, capture_output=True, check=True)
        header, *rows = run.stdout.splitlines()
        self.assertEqual(header, "rank,proof")
        self.assertEqual(len(rows), len(terms))
        for i, row in enumerate(rows):
            rank, label = row.split(",")
            self.assertEqual(int(rank), i)
            self.assertIn(label, ("none", "miss", "zero", "bound"))
            yield label

    def test_examples(self):
        terms = [blc.parse(ranges.program(38, r)) for r in
                 (4062706, 7718970, 4065430, 8370565)]
        for mode in (1, 3):
            self.assertEqual(list(self.labels(terms, mode)), ["miss", "zero", "bound", "bound"])
        for n in range(12, 18):
            for t, expected in zip(terms, (None, 0, 1, n)):
                if n%2 or expected is None:
                    with self.assertRaises(ValueError):
                        output(t, n, limit=50000)
                else:
                    self.assertEqual(output(t, n, limit=50000), expected)

    def test_large_controls(self):
        terms = [blc.parse(ranges.program(bits, rank)) for bits,rank in [
            (37,17419800),(37,17240150),(38,32144183),(40,101513046),
            (41,212276627),(41,207468131),(44,1381181561),(45,2578455278),
            (45,2578589256),(45,2578386727),(46,4832796108),(46,4832801613)]]
        for mode in range(4):
            self.assertEqual(list(self.labels(terms, mode)), ["none"] * len(terms))

    def test_small(self):
        rng = random.Random(497)
        terms = [f for size in range(4,21) for f in blc.generate("bits",size)]
        for bits in range(38,47):
            terms.extend(blc.parse(ranges.program(bits,rng.randrange(ranges.size(bits))))
                         for _ in range(100))
        trials = hits = 0
        all_labels = [list(self.labels(terms, mode)) for mode in range(4)]
        for t, labels in zip(terms, zip(*all_labels)):
            for n in range(12,18):
                try:
                    value = output(t, n, limit=1200)
                except TimeoutError:
                    continue
                except ValueError:
                    value = None
                trials += 1
                if type(value) is int:
                    hits += 1
                    self.assertNotIn("miss", labels, (t,n))
                    if value:
                        self.assertNotIn("zero", labels, (t,n))
        self.assertGreater(trials, 10000)
        self.assertGreater(hits, 500)
