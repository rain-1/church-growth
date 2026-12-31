from collections import Counter
import contextlib
import io
from unittest import TestCase

import blc
from blocks_bound import named
from depth628 import CASES, window
from frontier620 import variants
from frontier631 import LEADER, census, claims, previous, proof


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
                         {"above-Clock-partial": 1, "below-L": 6, "open": 23})
        low = {r["program"] for r in ledger if r["bound"] == "below-L"}
        self.assertEqual({int(clock[b]["rank"]) for b in low},
                         {17237758, 17238117, 17785342, 18670511, 18673168, 18677956})
        self.assertEqual(programs(data["open37"]), clock.keys() - low - {LEADER})
        self.assertEqual(programs(data["total37"]), total.keys() - low - {LEADER})
        self.assertEqual(len(data["total37"]), 22)
        self.assertEqual(len(data["open37"]), 7)
        transfer = data["transfer"]
        self.assertEqual(Counter(r["bound"] for r in transfer),
                         {"above-Clock-partial": 3, "below-L": 8})
        self.assertEqual(programs(data["remaining"]),
                         previous("remaining").keys() - programs(transfer))
        windows = {}
        for row in ledger + transfer:
            if row["bound"] != "open":
                t = blc.parse(row["matched"])
                self.assertIn((row["path"], row["steps"], t),
                              list(variants(blc.parse(row["program"]))))
                self.assertEqual(proof(row)["bound"], row["bound"])
                if row["bound"] == "above-Clock-partial":
                    windows[int(row["bits"]), int(row["rank"])] = window(t)
        self.assertEqual(windows, CASES)

    def test_no_overreach(self):
        # A period of one internal iteration does not decide the source.
        for text in (r"\m.m D (\a\b.b (b m a))",
                     r"\m.m (\x.x (\b\c.c (c x) b)) m",
                     r"\m.m m (\x.x (\a\b.b a x)) m",
                     r"\m.m (\x.x x (\a\b.b a x)) m"):
            self.assertFalse(any(claims(named(text))))
