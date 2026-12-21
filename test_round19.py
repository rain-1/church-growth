"""Controls for the 50-bit witness transfer and checks against the published ranges."""

import csv
import gzip
import unittest
from collections import Counter
from pathlib import Path

import blc
import ranges
import round10
import round19
from atlas import numeral


class Transfer(unittest.TestCase):
    def test_eta(self):
        self.assertEqual(round19.eta(numeral(1)), (0,))
        self.assertEqual(round19.eta(((1, 0),)), 0)
        self.assertEqual(round19.eta(((0, 0),)), ((0, 0),))
        self.assertEqual(round19.eta((((1,), 0),)), (((1,), 0),))

    def test_witnesses(self):
        rows = round10.rows(round19.LEDGER)
        with round19.index() as db:
            round10.verify(rows, lambda *args: round19.proves(db, *args))
            for row in rows:
                t = blc.parse(row["reduct"])
                p = tuple(map(int, row["parameters"].split()))
                witness = int(row["input"])
                proof = row["proof"]
                self.assertFalse(
                    round19.proves(
                        db, t, "no", proof, witness, (*p[:2], int("10010", 2))
                    )
                )
                self.assertFalse(round19.proves(db, t, "yes", proof, witness, p))
                self.assertEqual(db.lookup(bin(p[2])[3:])["full"], "diverge")
        self.assertEqual(Counter(r["input"] for r in rows), {"0": 151, "1": 196})
        self.assertEqual(sum(int(r["programs"]) for r in rows), 368)

    def test_published(self):
        for n in range(41, 45):
            path = Path("results") / str(n)
            with (path / "labels.csv").open() as f:
                labels = {int(r["byte"]): r for r in csv.DictReader(f)}
            details = {}
            if (path / "by_rank.csv").exists():
                with (path / "by_rank.csv").open() as f:
                    details = {int(r["rank"]): r for r in csv.DictReader(f)}
            checks = sorted(
                (ranges.rank(r["source"]), r)
                for r in round10.rows(round19.LEDGER)
                if len(r["source"]) == n
            )
            with gzip.open(path / "strict.bin.gz", "rb") as stream:
                for rank, row in checks:
                    stream.seek(rank)
                    verdict = labels[stream.read(1)[0]]
                    if verdict["proof"] == "by-rank":
                        verdict = details[rank]
                    for field in ("always", "proof", "input"):
                        self.assertEqual(verdict[field], row[field])
