import csv
from pathlib import Path
import tempfile
import unittest

import ait_import as ait
from ait_replay import output
import blc
import feedback_ladder
import ranges
import tromp_ladder as ladder
from atlas import numeral


def trees(m):
    if m == 1:
        yield 0
    for i in range(1, m):
        for a in trees(i):
            for b in trees(m - i):
                yield a, b


class Examples(unittest.TestCase):
    def test_parser(self):
        def read(s):
            t = ait.compile_term(ait.parse(s))
            self.assertEqual(t, blc.parse(blc.encode(t)))
            return t

        self.assertEqual(read(r"\h\f\n.n h f n"), ladder.H)
        self.assertEqual(read(r"let f = f in f"), ((0,), (ait.FIX, (0,))))
        self.assertEqual(read(r"let f = \f.f; in f"), ((0,), (0,)))
        self.assertEqual(
            read(r"let x = \a.a; y = \z.x z in y"), ((((0,), ((1, 0),)),), (0,))
        )
        for text in [r"\x.", r"(\x.x", r"let x = \a.a in y", r"\a.a ;", r"\a.a!"]:
            with self.assertRaises(ValueError):
                read(text)
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "n.lam"
            f.write_text("-- test\n" + r"let 2 = \f\x.f(f x); y' = 2 2 in y'")
            self.assertEqual(ait.source(f, "2", inline=True), numeral(2))
            self.assertEqual(output(ait.source(f)), 4)
        with self.assertRaises(TimeoutError):
            output((((0, 0),), ((0, 0),)), limit=100)

    def test_replay(self):
        with open("results/ait.csv") as f:
            rows = list(csv.DictReader(f))
        self.assertEqual(len(rows), 35)
        self.assertEqual(sum(bool(r["unoptimized_bits"]) for r in rows), 26)
        base = ladder.program()
        bits = blc.encode(base)
        self.assertEqual(bits, "00010101011000000001010110111011010101010")
        self.assertEqual(ranges.lookup(bits)[:2], (212276627, "yes"))
        for k in (0, 1, 2, 12, 100):
            f = feedback_ladder.program(k)
            self.assertEqual(ladder.compare(base, f), 1)
            self.assertEqual(ladder.compare(f, base), -1)
        self.assertEqual(ladder.compare(base, (0,)), None)
        self.assertEqual(ladder.compare(base, ladder.program((0, 0))), None)
        self.assertEqual(ladder.compare(base, base), 0)
        self.assertEqual(ladder.compare(ladder.program(0, (0, 0)), base), 1)
        self.assertEqual(
            ladder.compare(ladder.program(((0, 0), 0)), ladder.program(0, ((0, 0), 0))),
            1,
        )

    def test_boundary(self):
        for i in range(1, 5):
            for j in range(1, 5):
                for q in trees(i):
                    for c in trees(j):
                        f = ladder.program(q, c)
                        self.assertEqual(len(blc.encode(f)), 33 + 4 * (i + j))
                        strict = ladder.strict(ladder.clocks(f))
                        self.assertEqual(output(f, 0), 0 if strict else "I")
                        self.assertEqual(output(f, 1), 1)
                        self.assertEqual(ladder.compare(f, f), 0 if strict else None)
