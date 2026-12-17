import csv
from collections import Counter
from pathlib import Path
import unittest

import atlas
import blc
import domains
import replay27
import traps
import words


class WordTests(unittest.TestCase):
    def test_ledger(self):
        rows = list(replay27.rows(Path("results/initial28.csv")))
        self.assertEqual(len({r[0] for r in rows}), 99)
        self.assertEqual(Counter(r[1] for r in rows), dict(total=58, mixed=25, nowhere=16))
        with open("results/proofs28.csv") as src:
            self.assertEqual(list(csv.reader(src))[1:], [list(map(str, r)) for r in rows])

    def test_context(self):
        self.assertTrue(words.word(((1, (0, 1)),), (words.W,)))
        self.assertFalse(words.word(atlas.DUP, ()))
        self.assertFalse(words.word(((0, (1, 0)),), (words.W,)))
        self.assertFalse(words.word(0, (words.MAP,)))
        self.assertTrue(words.word((0, 1), (words.MAP, words.W)))
        self.assertEqual(words.simplify(((((1, 0),),), 2)), ((3, 0),))
        self.assertIsNone(words.prove((atlas.OMEGA,)))

    def test_stack(self):
        a = (((0, 0), atlas.I),)
        self.assertEqual(traps.product((a, a)), 2)
        self.assertEqual(traps.product((a, atlas.I)), 0)
        self.assertEqual(traps.product((atlas.I, a)), 0)
        self.assertEqual(traps.product((a, ((1,),))), 0)
        self.assertFalse(traps.growing(((0, ((0, atlas.I),)), 0)))

    def test_whnf(self):
        # The infinite-binder example returns a lambda at input two.
        f = atlas.diagonal(((0, traps.H),))
        self.assertEqual(domains.cutoff(f), (2, "infinite-binders"))
        self.assertEqual(blc.run((f, atlas.numeral(2))).status, "halt")
        self.assertIsInstance(atlas.point(f, 1), int)

    def test_regressions(self):
        for bits in ("00011000000101101001110110", "00011000000101110110011010",
                     "000101100001100001101000110", "000101100001011000001100001101010"):
            self.assertIsNone(words.prove(blc.parse(bits)))

    def test_recoveries(self):
        import recoveries
        rows = [row for p in Path("results/exploratory").glob("scan*.csv")
                for row in recoveries.scan(p)]
        self.assertEqual(len(rows), 8)
        for bits, n, internal, proof in rows:
            self.assertEqual(n, 0)
            self.assertFalse(internal)
            self.assertTrue(proof)
        f = blc.parse("00010001101000010101101101000110")
        for n in range(1, 5):
            self.assertEqual(atlas.point(f, n, 100000), 25+5*n)
