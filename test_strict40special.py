import csv
from pathlib import Path
import unittest

import blc
import dag38
from blocks_bound import named
from ait_replay import output
import strict40special as s


class Special(unittest.TestCase):
    def test_archive(self):
        yes = {108, 174, 393, 394, 648, 676, 677, 721, 764, 767, 797, 809, 812, 813,
               824, 825, 826, 827, 857, 881, 883, 903, 909, 916, 921, 925, 995}
        no = {122: 6, 324: 2, 817: 7, 869: 7, 898: 3}
        with Path("results/ordinal40.csv").open() as src:
            terms = {int(r["case"]): blc.parse(r["program"]) for r in csv.DictReader(src)
                     if r["bits"] == "40" and r["strict"] == "conditional"}
        for k in sorted(yes | no.keys()):
            verdict = s.prove(terms[k])
            self.assertIsNotNone(verdict, k)
            self.assertEqual(verdict[0], "no" if k in no else "yes", k)
            if k in no:
                self.assertTrue(verdict[1].endswith("-" + str(no[k])))
            self.assertEqual([output(terms[k], n) for n in (0, 1)],
                             [0, {174: 0, 393: 2, 394: 2}.get(k, 1)], k)

    def test_numeric(self):
        for t in (s.SQUARE, s.TWO_SEEDS):
            for n in (2, 3):
                self.assertTrue(s.numerical(s.diagonal(t, n)))
        self.assertTrue(s.marked_pair())
        self.assertTrue(s.six_start())
        for n in range(2, 7):
            self.assertEqual(dag38.classify(s.PUSH, n, 40, 12, 100000, 2, read_index=True), n)
        self.assertFalse(s.numerical(set()))
        self.assertTrue(s.reversal_rank(named(r"D (\a\b.b (b b) a (\c.c b) b)")))
        self.assertFalse(s.reversal_rank(named(r"D (\a\b.b (a b) a (\c.c b) b)")))

    def test_residues(self):
        # The extra factor five distinguishes a reversal power from a numeral.
        body, probe = s.tower(s.REVERSAL)
        v = s.solve(body, s.apps(s.at(7), probe, s.st.N), 7,
                    mod=60, minimum=7, exact=True)
        self.assertEqual(v, {("l", 6, s.compile_body(body, s.st.N), 43)})
        for n, mod in ((3, 12), (5, 60)):
            v = s.solve(body, s.apps(s.at(n), probe, s.st.N), n,
                        mod=mod, minimum=n, exact=True)
            self.assertTrue(s.numerical(v))

    def test_negative_controls(self):
        self.assertIsNone(s.prove(named(r"\n.n (\a\b.b b) n n n")))
        self.assertIsNone(s.prove(named(r"\n.n (\a\b.b a b) n I n")))
        self.assertIsNone(s.prove(named(r"D D")))
        self.assertIsNone(s.prove(blc.parse("00010101011000000001010110111011010101010")))
        self.assertFalse(s.reversal_failure(s.PAIR))
