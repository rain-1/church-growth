import csv
import sys
import unittest
from collections import Counter

import blc
import blocks_bound as blocks
import dag38
import landmarks
import ordinal40
import word_bound
from ait_replay import output
from atlas import numeral
from symbolic import D, I


def source(n, case):
    return blc.parse(next(r["program"] for r in ordinal40.rows(ordinal40.LEDGER)
                          if int(r["bits"]) == n and int(r["case"]) == case))


class Words(unittest.TestCase):
    def test_examples(self):
        for case in (139, 224, 276, 281, 295, 360, 371, 380):
            self.assertTrue(word_bound.prove(source(39, case)), case)
        self.assertFalse(word_bound.prove((D, D)))
        self.assertFalse(word_bound.prove(source(39, 281), budget=1))
        self.assertFalse(word_bound.prove(blocks.TRAP))
        self.assertTrue(word_bound.prove(blocks.eta(source(40, 324))))

    def test_query(self):
        for case in (520, 521):
            self.assertIn("word-", blocks.certificate(source(40, case)))
        self.assertIn("if strict", ordinal40.classify(blc.encode(source(39, 281))))
        self.assertIn("input 3", ordinal40.classify(blc.encode(blocks.TRAP)))
        self.assertEqual(ordinal40.classify("00010101011000000001010110111011010101010"),
                         "unsupported")
        with self.assertRaises(ValueError):
            ordinal40.classify("10")

    def test_controls(self):
        for f in list(landmarks.examples())[2:]:
            self.assertIsNone(blocks.certificate(f))
        self.assertFalse(word_bound.prove(blocks.named(r"\n.n (D D) n")))
        for f in landmarks.examples():
            self.assertIsNone(blocks.rejection(f))


class Blocks(unittest.TestCase):
    def test_marks(self):
        self.assertFalse(blocks.descending((0, 0)))
        self.assertFalse(blocks.descending(((0, 1), 0)))
        self.assertTrue(blocks.descending((0, ((0, 2), 1))))
        self.assertTrue(blocks.descending(((1, 0), (0, ((1, 0), 1)))))
        self.assertTrue(blocks.descending(source(39, 364)[1][0][0]))
        self.assertTrue(blocks.descending(source(40, 881)[1][0][0]))
        self.assertTrue(blocks.towers(source(39, 212)))
        self.assertTrue(blocks.towers(source(40, 721)))
        self.assertFalse(blocks.towers(blocks.TRAP))

    def test_growing_power(self):
        self.assertEqual(source(40, 481), blocks.TRAP_ITERATED)
        self.assertEqual(source(40, 823), blocks.TRAP)
        for n in (0, (0, 0), ((0, 0), 0)):
            tower = (blocks.TRAP[0][0][0][0], n)
            for body in (((tower, n), n), ((n, tower), n)):
                self.assertEqual(blocks.rejection((body,)), ("growing-power", 3))
        self.assertIsNone(blocks.rejection(blocks.named(r"\n.n (\b\c.c (c b c)) n n n")))
        self.assertEqual(output(blocks.TRAP, 2), 16)


class Equations(unittest.TestCase):
    def test_exact(self):
        for size, case, value in [
            (39, 372, lambda n: n), (40, 174, lambda n: 0),
            (40, 393, lambda n: 2*n), (40, 394, lambda n: 2*n),
            (40, 648, lambda n: n), (40, 677, lambda n: n), (40, 921, lambda n: n)
        ]:
            f = source(size, case)
            for n in range(2, 9):
                self.assertEqual(dag38.classify(f, n, 40, 12, 50000, 2, read_index=True),
                                 value(n), (size, case, n))
        self.assertEqual(output(source(39, 361), 3), 0)
        for n in range(2, 6):
            self.assertEqual(output(source(39, 380), n), n)

    def test_six_columns(self):
        from last_loss import contract

        def normal(t):
            for _ in range(3000):
                u = contract(t)
                if u is None:
                    return t
                t = u
            self.fail("unexpectedly long beta reduction")

        f = source(39, 372)[1]
        k_i = (I,)
        p = [f]
        for _ in range(4):
            p.append((p[-1],))
        x = numeral(2)
        for _ in range(4):
            x = f, x
            for t, y in zip([I, k_i, *p[1:]], [I, k_i, I, (f, I), f, p[1]], strict=True):
                self.assertEqual(normal((x, t)), normal(y))


class Ledger(unittest.TestCase):
    def test_dispatch(self):
        with ordinal40.LEDGER.open() as stream:
            rows = list(csv.DictReader(stream))
        self.assertEqual(len({r["program"] for r in rows}), 173)
        observed = Counter((r["bits"], r["strict"]) for r in rows)
        self.assertEqual(observed, {("39", "yes"): 11, ("39", "no"): 4, ("39", "conditional"): 14,
                                    ("40", "yes"): 53, ("40", "no"): 35, ("40", "conditional"): 56})
        for r in rows:
            if r["method"] in ("bound", "refute"):
                self.assertTrue(ordinal40.check(r, None), r)
                self.assertFalse(ordinal40.check(dict(r, rule="unknown"), None))
                if r["method"] == "bound":
                    self.assertFalse(ordinal40.check(dict(r, strict="yes"), None))

    def test_archive(self):
        import round19
        old = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(5000)
            with round19.index() as db:
                result = ordinal40.audit(db)
        finally:
            sys.setrecursionlimit(old)
        self.assertEqual(sum(stat.total() for stat, _ in result.values()), 201005449)
