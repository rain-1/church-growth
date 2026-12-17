import csv
from collections import Counter
from pathlib import Path
import unittest

import atlas
import blc
import domains
import persistent as p
import rank
import replay27


class RankTests(unittest.TestCase):
    def test_replay(self):
        rows = list(replay27.rows(Path("results/exploratory/scan29.csv")))
        self.assertEqual(len({r[0] for r in rows}), 103)
        self.assertEqual(Counter(r[1] for r in rows), dict(total=28, mixed=29, nowhere=46))
        with open("results/proofs29.csv") as src:
            self.assertEqual(list(csv.reader(src))[1:], [list(map(str, r)) for r in rows])

    def test_transfer(self):
        def read(path):
            with open(path) as src:
                return {row["program"] for row in csv.DictReader(src)}
        old = read("results/exploratory/scan30.csv")
        rest = read("results/frontier30.csv")
        self.assertLess(rest, old)
        with open("results/transfer30.csv") as src:
            rows = list(csv.reader(src))[1:]
        self.assertEqual({r[0] for r in rows}, old - rest)
        for b, status, k, rule in rows:
            self.assertEqual(replay27.resolve(b), (status, int(k), rule))

    def test_six_permutations(self):
        for index, body in enumerate(rank.PAIRS):
            step = ((0, (body,)),)
            f = atlas.diagonal(step)
            if index in (0, 4):
                self.assertEqual(rank.prove(f)["rule"], "rank")
                self.assertIsNone(domains.cutoff(f))
            else:
                self.assertIsNone(rank.prove(f))
                self.assertEqual(domains.cutoff(f), (2, "trajectory"))
            g = ((((0, ((body,),)), 0), 0),)
            self.assertEqual(rank.prove(g)["rule"], "numeral-action")

    def test_reject(self):
        for term in [atlas.I, atlas.DUP, atlas.K, atlas.numeral(0),
                     (atlas.DUP, atlas.I), ((atlas.K, atlas.I), atlas.OMEGA)]:
            self.assertIsNone(p.certificate(term))
        self.assertEqual(p.infer(atlas.OMEGA), p.D)
        self.assertEqual(p.infer((atlas.numeral(0), atlas.OMEGA)), 0)
        self.assertEqual(p.infer((atlas.numeral(3), atlas.OMEGA)), p.D)
        self.assertEqual(p.infer((atlas.OMEGA,)), p.D)
        self.assertIsNone(p.certificate(blc.parse("000101100001011000001100001101010")))

    def test_substitution(self):
        # The result of applying a productive function to a wrapped
        # operand need only be productive, not divergent.
        t = ((0, (0, (1,))),)
        self.assertEqual(p.infer(t, wrapped=True), p.P)
        self.assertEqual(p.infer((t, (t,)), wrapped=True), p.P)
        self.assertEqual(p.infer((t, t), wrapped=True), p.D)

    def test_layers(self):
        from study import layer_score
        for rule, bits in [
            ("constant-swap", "00010110000110000001110111010"),
            ("constant-coat", "00010110000110000001111011010"),
            ("coat-square", "00010110000110100000011110110"),
        ]:
            f = blc.parse(bits)
            self.assertEqual(rank.prove(f)["rule"], rule)
            for n in range(6):
                self.assertEqual(atlas.point(f, n, 100000), layer_score(rule, n))
