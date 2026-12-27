import csv
import unittest
from collections import Counter

import atlas
import blc
import exchange29
import feedback_ladder as ladder
import numerals
import partial29
import partial_masks as masks
import partial_probe as probe
import partial_reset
from test_feedback_ladder import normal


class Partial(unittest.TestCase):
    def test_feedback(self):
        for i in range(5):
            f = ladder.program(i, 0)
            self.assertEqual(len(blc.encode(f)), 29+4*i)
            self.assertIsNone(ladder.recognize(f))
            self.assertEqual(ladder.recognize(f, partial=True)[0], i)
            self.assertEqual(normal((f, atlas.numeral(0))), (0,))
            self.assertEqual(normal((f, atlas.numeral(1))), atlas.numeral(1))
            self.assertEqual(ladder.compare(f, ladder.program(i), partial=True), -1)
            if i:
                self.assertEqual(ladder.compare(f, ladder.program(i-1), partial=True), 1)
        self.assertIsNone(ladder.recognize((0,), partial=True))

    def test_exchange(self):
        for n in range(2, 36):
            h, k, _, _ = exchange29.audit(n)
            self.assertEqual((h == 0, k == 0), exchange29.numerical(n))
        for t in (exchange29.P, exchange29.Q):
            for i in (0, 1):
                self.assertEqual(normal((blc.parse(t), atlas.numeral(i))), atlas.numeral(i))
        h = blc.encode(ladder.program(0, 0))
        self.assertEqual([partial29.leader_at(n) for n in range(24, 36)],
                         [exchange29.P if r in (0, 4, 6, 8, 10) else h for r in range(12)])
        with self.assertRaises(ValueError):
            partial29.leader_at(23)

    def test_probes(self):
        for bits, fn in (
            ("0001100000011100111000110", probe.wrong_word),
            ("0001100001110000111000110", probe.wrong_word),
            ("0001011000000111001101010", probe.superpower),
            ("0001011000000101110101010", probe.superpower),
        ):
            f = blc.parse(bits)
            self.assertTrue(fn(f))
            for n in range(2, 7):
                self.assertIs(numerals.concrete(f, n), False)
        for f in ((0,), ladder.program(0, 0), blc.parse(exchange29.P)):
            self.assertFalse(probe.superpower(f))
            self.assertFalse(probe.wrong_word(f))
        # M (λa b.a b) yields exactly M on all positive inputs.
        self.assertFalse(probe.wrong_word(((0, (((1, 0),),)),)))

    def test_masks(self):
        self.assertEqual(masks.period("101101"), "101")
        self.assertEqual(masks.period("10110"), "10110")
        self.assertEqual(masks.mask(blc.parse("000101100001100011010"))[1], "10")
        self.assertEqual(masks.mask(blc.parse(exchange29.P))[1], "100010101010")
        self.assertEqual(masks.mask(blc.parse(exchange29.Q))[1], "100000")
        self.assertEqual(masks.mask(ladder.program(0, 0))[1], "1")
        # A nonzero cap mod 6 must not rotate the residues.
        f = blc.parse("000101100001100000111010")
        self.assertEqual(masks.dag_mask(f, 8, 6, 0), "100")
        with (partial29.OUT / "masks.csv").open() as source:
            for row in csv.DictReader(source):
                if row["mask"] == "?":
                    self.assertGreater(len(row["program"]), 26)
                    continue
                t = blc.parse(row["program"])
                start, s = int(row["from"]), row["mask"]
                for n in range(start, start+len(s)):
                    result = numerals.concrete(t, n, fuel=3000)
                    if result is not None:
                        self.assertEqual(result, s[n % len(s)] == "1", (row, n))

    def test_probes_against_census(self):
        hits = 0
        for row in partial29.records():
            if row["domain"] != "total":
                continue
            t = blc.parse(row["program"])
            if probe.wrong_word(t) or probe.superpower(t):
                hits += 1
                self.assertNotEqual(row["eventually"], "yes", row)
                for n in range(2, 11):
                    self.assertIs(numerals.concrete(t, n, fuel=2000), False, (row, n))
        self.assertEqual(hits, 4968)

    def test_small(self):
        seen = set()
        for row in partial29.records(26):
            if len(row["program"]) == 26:
                t = blc.parse(row["program"])
                if partial29.display(t) in masks.ABSENT26:
                    seen.add(partial29.display(t))
                    for n in range(3, 10):
                        self.assertIs(numerals.concrete(t, n), False, (row, n))
        self.assertEqual(seen, masks.ABSENT26)

    def test_bounds(self):
        with (partial29.OUT / "bounds.csv").open() as source:
            rows = list(csv.DictReader(source))
        self.assertEqual(len(set(row["program"] for row in rows)), 4394)
        counts = Counter(row["comparison"] for row in rows)
        self.assertEqual(counts, {"crosses": 1, "equal": 1, "below": 4392})
        for row in rows:
            if row["method"] in ("absent", "arithmetic"):
                continue
            t = blc.parse(row["program"])
            result, method, g = partial29.bound(t)
            self.assertEqual((result, method, blc.encode(g)),
                             (row["comparison"], row["method"], row["representative"]))
        with self.assertRaises(ValueError):
            partial29.bound(partial_reset.source(0))

    def test_reset(self):
        tags = {"numeral": "N", "other-normal-form": "X", "head-divergent": "D"}
        f = blc.parse(partial_reset.BITS)
        self.assertEqual("".join(tags[partial_reset.profile(f, n)] for n in range(13)),
                         "NXXDXDNDXDXDN")
        partial_reset.identities()
        partial_reset.budgets()
