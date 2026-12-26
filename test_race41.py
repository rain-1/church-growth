import csv
import gzip
from collections import Counter
import unittest

import arrows41
from ait_replay import output
from atlas import numeral
import blc
from blocks_bound import descending
import race41
import ranges
from symbolic import D, I


class Race(unittest.TestCase):
    def test_table(self):
        with open("results/race41.csv") as f:
            data = csv.reader(f)
            self.assertEqual(next(data), "bits rank program status rule counterexample".split())
            for bits, counts in [(41, (4, 2, 4, 10)), (42, (1, 1, 213, 184)),
                                 (43, (0, 1, 485, 438)), (44, (0, 3, 1193, 1016))]:
                stats = Counter()
                seen = set()
                for row in race41.overlay(bits):
                    self.assertEqual(next(data), list(map(str, row)))
                    self.assertNotIn(row[1], seen)
                    seen.add(row[1])
                    stats[row[3]] += 1
                self.assertEqual(tuple(stats[k] for k in ("yes", "no", "conditional", "open")), counts)
            self.assertIsNone(next(data, None))

    def test_arrow_limit(self):
        found = Counter()
        with gzip.open("results/41/proofs.csv.gz", "rt") as f:
            for record in csv.DictReader(f):
                label = record["proof"]
                if label not in ("arrow", "right"):
                    continue
                t = blc.parse(record["reduct"])
                found[label] += 1

                def passes(order):
                    def run(p):
                        return arrows41.prove(t, right=True, max_order=order, parity=p)
                    return run(None) or (run(0) and run(1))

                self.assertEqual(passes(1), label == "right")
                self.assertTrue(passes(2))
                if label == "arrow":
                    self.assertEqual(int(record["rank"]), 212276627)
        self.assertEqual(found, {"arrow": 1, "right": 15})
        with self.assertRaises(ValueError):
            arrows41.prove(I, max_order=4)

    def test_small_calls(self):
        sources = {int(row[1]): blc.parse(row[2]) for row in race41.overlay(41)}
        for rank, rule in [
            (170847530, "tower-parity"), (208255933, "own-builder"),
            (221763933, "paired-height"), (221778995, "zero-square"),
            (221780940, "linear-clock-3"), (221789483, "odd-identity"),
            (221834218, "demanded-copy"), (221838418, "self-powers")
        ]:
            self.assertEqual(race41.classify(sources[rank])[1], rule)
            self.assertEqual(ranges.rank(blc.encode(sources[rank])), rank)
        for n in range(5):
            self.assertEqual(output(sources[221778995], n), 0)
            self.assertEqual(output(sources[221789483], n), n % 2 * n)
        h = sources[221838418]
        for n in (0, 1):
            self.assertEqual(output(h, n), n)
            self.assertEqual(output(sources[208255933], n), n)
        ys = [numeral(2)]
        for _ in range(4):
            ys.append((h[1], ys[-1]))
        for x in ys:
            self.assertEqual(output(x, 2), 4)
            for y in ys:
                self.assertEqual(output(((x, (y,)), I), 2), 4)

    def test_clock(self):
        t = 1
        self.assertIsNone(race41.clock((D, ((t,),))))
        for r in range(1, 8):
            t = ((1, 0), t)
            self.assertEqual(race41.clock((D, ((t,),))), r)
            self.assertTrue(descending(t))
        self.assertIsNone(race41.clock((D, ((((1, 0), 0),),))))
        self.assertEqual(race41.classify((D, D)), ("open", "", ""))
