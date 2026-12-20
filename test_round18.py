"""Cross-corpus certificate replay and transfer controls."""

import unittest
from collections import Counter

import blc
import dag38
import numerals
import round10
import round18
from arithmetic import D, I, Z


class Transfer(unittest.TestCase):
    def test_demands(self):
        omega = D, D
        self.assertIn(("full", omega), list(round18.queries((omega,))))
        self.assertIn(("head", omega), list(round18.queries((omega, I))))
        self.assertNotIn(("full", omega), list(round18.queries(((I,), omega))))
        self.assertIn(("full", omega), list(round18.queries(((0, omega),))))
        # A nonnormal operand that is discarded after application.
        self.assertFalse(
            any(
                b == blc.encode(omega)
                for kind, b in round18.targets(((Z,), omega), 0, 0)
            )
        )

    def test_replay(self):
        data = round18.rows()
        with round18.Index(church=None) as db:
            round10.verify(data, lambda *args: round18.proves(db, *args))
            for row in data:
                n = int(row["input"])
                f = blc.parse(row["source"])
                params = tuple(map(int, row["parameters"].split()))
                self.assertFalse(
                    round18.proves(
                        db,
                        blc.parse(row["reduct"]),
                        "no",
                        row["proof"],
                        n,
                        (*params[:2], int("10010", 2)),
                    )
                )
                self.assertIsNot(numerals.concrete(f, n, 1000), True)
                self.assertNotEqual(dag38.classify(f, n, 12, 12, 1000, 2), "+")
        self.assertEqual(
            Counter(r["proof"] for r in data),
            Counter({"closed-head": 524, "closed-full": 117}),
        )
        self.assertEqual(sum(int(r["programs"]) for r in data), 665)
