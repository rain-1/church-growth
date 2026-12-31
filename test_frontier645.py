import contextlib
import io
from collections import Counter
from unittest import TestCase

import blc
from frontier620 import variants
from frontier636 import previous, proof
from frontier640 import DEST as PRIOR
from frontier645 import census, METHODS


class Partition(TestCase):
    def test_queues(self):
        def programs(rows):
            bits = {r["program"] for r in rows}
            self.assertEqual(len(bits), len(rows))
            return bits
        with contextlib.redirect_stdout(io.StringIO()):
            data = dict(census())
        ledger = data["ledger"]
        cascade = previous("open37", PRIOR)
        total = previous("total37", PRIOR)
        self.assertEqual(programs(ledger), cascade.keys() | total.keys())
        self.assertEqual(Counter(r["bound"] for r in ledger),
                         {"below-L": 2, "open": 18})
        low = {r["program"] for r in ledger if r["bound"] == "below-L"}
        partial = {r["program"] for r in ledger if r["bound"] == "partial"}
        self.assertEqual({int(cascade[b]["rank"]) for b in low}, {18672415, 18675853})
        self.assertEqual({int(cascade[b]["rank"]) for b in partial}, set())
        a, t = programs(data["open37"]), programs(data["total37"])
        self.assertEqual(a, cascade.keys() - low)
        self.assertEqual(t, total.keys() - low - partial)
        self.assertEqual({int(cascade[b]["rank"]) for b in a & t}, {17237989})
        self.assertEqual((len(a), len(t), len(a | t)), (2, 17, 18))
        for row in ledger:
            if row["bound"] != "open":
                match = blc.parse(row["matched"])
                self.assertIn((row["path"], row["steps"], match),
                              list(variants(blc.parse(row["program"]))))
                self.assertEqual(proof(row, METHODS)["bound"], row["bound"])
