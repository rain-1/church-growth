"""Audit the archived run without requiring another timed competition."""

import csv
import sys
import unittest

import blc
from reach_church import OUT, methods, panels


class ChurchMatrix(unittest.TestCase):
    def test_matrix(self):
        with (OUT / "church.csv").open() as f:
            header, *rows = csv.reader(f)
        self.assertEqual(header[4:], list(methods()))
        self.assertEqual([r[:4] for r in rows], list(map(list, panels())))
        self.assertEqual(len(rows), len({r[1] for r in rows}))
        with (OUT / "retry.csv").open() as f:
            h, *retry = csv.reader(f)
        self.assertEqual(header, h)
        self.assertEqual(
            [r[:4] for r in retry], [r[:4] for r in rows if "1" not in r[4:]]
        )
        for r in retry:
            self.assertIn("1", r[4:])

    def test_replay_wins(self):
        old = sys.getrecursionlimit()
        self.addCleanup(sys.setrecursionlimit, old)
        sys.setrecursionlimit(3000)
        fs = methods()
        for filename in ("church.csv", "retry.csv"):
            with (OUT / filename).open() as f:
                for r in csv.DictReader(f):
                    g = blc.parse(r["bits"])
                    for name, fn in fs.items():
                        self.assertIn(r[name], ("1", "0", "?", "!"))
                        if r[name] == "1":
                            self.assertEqual(fn(g), r["truth"], (name, r["bits"]))


if __name__ == "__main__":
    unittest.main()
