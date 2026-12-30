"""Controls for the closure grammar and the hand reduction of note 518."""
import unittest

import blc
import flow518 as flow
from ait_replay import output
from atlas import numeral
from blocks_bound import named
from fold499 import U
from ranges import program
from shortlist35 import nf
from symbolic import K


SOURCE = blc.parse(program(38, 32117783))


class ClosureGrammar(unittest.TestCase):
    def test_stack(self):
        b = named(r"\b\c.b c (\d.c)")
        f = named(r"\a.a (a (\b\c.b c (\d.c)))")
        self.assertEqual(SOURCE, (((0, f), 0),))
        kb = nf((K, b))
        y2 = nf((b, (b, b)))
        for x, y in ((b, y2), (y2, kb), (kb, b)):
            self.assertEqual(nf((f, x)), y)
        y = b
        for r in range(1, 21):
            y = nf((b, y))
            self.assertEqual(nf((y, b)), nf((K, kb)) if r == 1 else (b, nf((b, kb)), kb)[r % 3])
            if r % 2 == 0:
                self.assertEqual(nf((y, kb)), kb)
            if r == 8:
                y8 = y
        for n, result in enumerate((numeral(0), b, y8, b, b)):
            self.assertEqual(nf((SOURCE, numeral(n))), result)

    def test_obligations(self):
        self.assertEqual(flow.prove(SOURCE), "0-cap1")
        for table in ("functions", "calls", "pumps", "powers", "heads"):
            g = flow.generate(SOURCE, *flow.POLICIES[0])
            self.assertEqual(flow.check(SOURCE, g, 1, True), "cap1")
            getattr(g, table).clear()
            self.assertIsNone(flow.check(SOURCE, g, 1, True))
        g = flow.generate(SOURCE, *flow.POLICIES[0])
        g.pumps[next(iter(g.pumps))] = flow.N
        self.assertIsNone(flow.check(SOURCE, g, 1, True))
        self.assertIsNone(flow.check(SOURCE, g, 0, True))
        with self.assertRaises(ValueError):
            flow.prove(0)
        self.assertIsNone(flow.prove(U))

    def test_productive_cycles(self):
        g = flow.Grammar({1: {("chain", 1)}, 2: {("chain", 1), ("x",)}},
                         {}, {}, {}, set())
        self.assertEqual(flow.bound(g, 1), "miss")
        self.assertEqual(flow.bound(g, 2), "cap0")
        g.heads[1].add(("chain", 2))
        self.assertIsNone(flow.bound(g, 2))

    def test_small(self):
        checked = 0
        for size in range(4, 18):
            for b in blc.generate("bits", size):
                try:
                    g = flow.generate(b, *flow.POLICIES[0])
                except (flow.Limit, RecursionError):
                    continue
                label = flow.check(b, g, 1, True)
                if label:
                    for n in (1, 2, 5):
                        try:
                            ans = output(b, n, limit=500)
                        except (TimeoutError, RecursionError, ValueError):
                            continue
                        if type(ans) == int:
                            self.assertNotEqual(label, "miss")
                            cap = 0 if label == "guard" else int(label[3:])
                            self.assertLessEqual(ans, cap)
                            checked += 1
        self.assertGreater(checked, 5)
