import csv
import tempfile
import unittest
from pathlib import Path

import blc
import exchange653
import positive654
import size652 as s
import words652 as w
from atlas import OMEGA


class FullSize(unittest.TestCase):
    def test_guarded_words(self):
        # G can absorb unbounded right-application depth. A bare numeral cannot.
        reverse = ((0, 1),)
        self.assertEqual(w.infer(reverse, (w.G,)), w.G)
        self.assertEqual(w.infer(reverse, (w.N,)), 1)
        self.assertEqual(w.infer(reverse, (2,)), 3)
        self.assertEqual(w.infer(((1, 0),), (w.N,)), w.N)
        self.assertEqual(w.act(w.G, w.N), w.G)
        self.assertEqual(w.act(w.N, w.G), w.G)
        self.assertEqual(w.act(3, 0), 2)
        self.assertEqual(w.act(3, 4), 4)
        self.assertIsNone(w.prove(0))
        self.assertIsNone(w.prove((OMEGA,)))

    def test_no_diagonal_relabelled(self):
        for t in s.DIAGONALS:
            self.assertIsNone(w.prove(blc.parse(t)))
            self.assertEqual(positive654.prove(blc.parse(t)), "omega-twice")
            self.assertEqual(s.classify(t)[:2], ("diagonal", s.DIAGONALS[t]))
        self.assertEqual(s.DIAGONALS[exchange653.I], "I")

    def test_exceptions(self):
        used, phases = set(), []
        with (s.OUT / "exceptions.csv").open() as f:
            for r in csv.DictReader(f):
                if r["method"].startswith("case/"):
                    used.add(r["term"])
                if r["method"].startswith("guarded/"):
                    phases.append(r["term"])
                if r["method"].startswith(("guarded/", "case/")):
                    k, m, t = s.classify(r["program"])
                    self.assertEqual((k, m, blc.encode(t)),
                                     ("primitive", r["method"], r["representative"]))
        self.assertEqual(used, set(s.SPECIAL))
        self.assertEqual(len(phases), 17)

    def test_phases(self):
        self.assertIsNone(s.lead({"a": [4, 2], "b": [3]}))
        self.assertIsNone(s.lead({"a": [3, 5], "b": [3]}))
        self.assertIsNone(s.lead({"a": [4, 7], "b": [3, 6, 3]}))
        self.assertEqual(s.lead({"a": [4, 7], "b": [3, 6]}), "a")

    def test_small_census(self):
        with tempfile.TemporaryDirectory() as path:
            s.audit(8, Path(path))
            with (Path(path) / "leaders.csv").open() as f:
                self.assertEqual([r["shortest_programs"] for r in csv.DictReader(f)],
                                 ["0010"] * 3 + ["0000110", "00011010"])

    def test_counts(self):
        with (s.OUT / "coverage.csv").open() as f:
            rows = list(csv.DictReader(f))
        for r in rows:
            self.assertEqual(blc.count("bits", int(r["bits"])),
                             sum(int(x) for k, x in r.items() if k != "bits"))
        early = [r for r in rows if int(r["bits"]) <= 29]
        self.assertEqual([sum(int(r[col]) for r in early) for col in
                          ("excluded", "size-law", "primitive", "diagonal",
                           "omega-twice", "open")], [818, 348411, 4388, 6, 0, 0])
