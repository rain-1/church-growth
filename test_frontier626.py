from collections import Counter
import contextlib
import io
from unittest import TestCase

import blc
from blocks_bound import named
from frontier620 import variants
from frontier626 import census, claims, previous, proof


class Partition(TestCase):
    def test_queues(self):
        def programs(rows):
            bits = {r["program"] for r in rows}
            self.assertEqual(len(bits), len(rows))
            return bits
        with contextlib.redirect_stdout(io.StringIO()):
            data = dict(census())
        ledger = data["ledger"]
        clock, total = previous("open37"), previous("total37")
        self.assertEqual(programs(ledger), clock.keys() | total.keys())
        self.assertEqual(Counter(r["bound"] for r in ledger),
                         {"partial": 1, "below-L": 34, "open": 29})
        low = {r["program"] for r in ledger if r["bound"] == "below-L"}
        partial = {r["program"] for r in ledger if r["bound"] == "partial"}
        self.assertEqual(programs(data["open37"]), clock.keys() - low)
        self.assertEqual(programs(data["total37"]), total.keys() - low - partial)
        self.assertEqual(len(data["total37"]), 28)
        self.assertEqual(len(data["open37"]), 14)
        transfer = data["transfer"]
        self.assertEqual(Counter(r["bound"] for r in transfer),
                         {"partial": 3, "below-L": 18})
        new = {r["program"] for r in transfer if r["bound"] == "below-L"}
        self.assertEqual(programs(data["remaining"]), previous("remaining").keys() - new)
        for row in ledger + transfer:
            if row["bound"] != "open":
                self.assertIn((row["path"], row["steps"], blc.parse(row["matched"])),
                              list(variants(blc.parse(row["program"]))))
                self.assertEqual(proof(row)["bound"], row["bound"])

    def test_different_uses(self):
        for text, grade in (
                (r"\m.m D (\a\b.b (b m a))", "partial"),
                (r"\m.m (D (\a\b.b (b m a))) m", "below-L")):
            self.assertEqual({p[1] for p in claims(named(text))}, {grade})
        for text in (r"\m.m m (\x.x (\a\b.b a x)) m",
                     r"\m.m (\x.x x (\a\b.b a x)) m"):
            self.assertFalse(any(claims(named(text))))
