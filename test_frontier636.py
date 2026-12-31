from collections import Counter
import contextlib
import io
from unittest import TestCase

import blc
from frontier620 import variants
from frontier636 import census, previous, proof


class Partition(TestCase):
    def test_queues(self):
        def programs(rows):
            bits = {r["program"] for r in rows}
            self.assertEqual(len(bits), len(rows))
            return bits
        with contextlib.redirect_stdout(io.StringIO()):
            data = dict(census())
        ledger = data["ledger"]
        cascade, total = previous("open37"), previous("total37")
        self.assertEqual(programs(ledger), cascade.keys() | total.keys())
        self.assertEqual(Counter(r["bound"] for r in ledger),
                         {"partial": 2, "below-L": 2, "open": 19})
        low = {r["program"] for r in ledger if r["bound"] == "below-L"}
        partial = {r["program"] for r in ledger if r["bound"] == "partial"}
        self.assertEqual({int(cascade[b]["rank"]) for b in low}, {18673733, 18890751})
        self.assertEqual({int(cascade[b]["rank"]) for b in partial}, {18672415, 18675781})
        self.assertEqual(programs(data["open37"]), cascade.keys() - low)
        self.assertEqual(programs(data["total37"]), total.keys() - low - partial)
        self.assertEqual({int(total[b]["rank"]) for b in
                          programs(data["open37"]) & programs(data["total37"])},
                         {17237989, 18675853})
        self.assertEqual(len(data["total37"]), 18)
        self.assertEqual(len(data["open37"]), 5)
        transfer = data["transfer"]
        self.assertEqual({(int(r["bits"]), int(r["rank"])) for r in transfer},
                         {(39, 64191718), (40, 88682547), (41, 225914918)})
        self.assertEqual(Counter(r["bound"] for r in transfer), {"below-L": 3})
        self.assertEqual(programs(data["remaining"]),
                         previous("remaining").keys() - programs(transfer))
        for row in ledger + transfer:
            if row["bound"] != "open":
                t = blc.parse(row["matched"])
                self.assertIn((row["path"], row["steps"], t),
                              list(variants(blc.parse(row["program"]))))
                self.assertEqual(proof(row)["bound"], row["bound"])
