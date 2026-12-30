"""Independent finite checks for the suspended-call grammar of report 524."""
import unittest

import blc
from ait_replay import output
from algebra524 import F, N, X, Limit, check, generate, prove
from atlas import numeral
from blocks_bound import named
from fold499 import U
from ranges import program
from shortlist35 import nf
from symbolic import I, K


def source(rank):
    return blc.parse(program(38, rank))


class SuspendedCalls(unittest.TestCase):
    def test_return(self):
        b = source(32088994)
        self.assertEqual(b, named(r"\m.m (\a\b.a a (a b (\c.b))) m"))
        self.assertEqual(prove(b), "7-miss")
        self.assertIsNone(prove(b, lazy=False))
        self.assertEqual(nf((b, numeral(0))), numeral(0))
        self.assertEqual(nf((b, numeral(1))), named(r"\x\y.x (\w.x) y"))
        # For rigid u, B(K u) = Q u. No need to evaluate an actual infinite call.
        for n in (1, 2, 3):
            m = numeral(n)
            step = b[0][0][1]
            self.assertEqual(nf(((step, m), (K, 0))), nf(((m, m), 0)))

    def test_wrappers(self):
        b = source(24669230)
        self.assertEqual(b, named(r"\m.D (m (\a.m (a (\b\c.b)) a))"))
        self.assertEqual(prove(b), "6-miss")
        self.assertEqual(nf((b, numeral(0))), I)
        for n in range(1, 5):
            f = ((numeral(n), (0, K)), 0),
            self.assertEqual(nf((f, K)), K)
            self.assertEqual(nf((f, (K, 0))), nf(((numeral(n), 0), (K, 0))))
            y = 0
            for _ in range(5):
                self.assertEqual(nf((f, (K, (K, y)))), nf(y))
                y = K, y
            if n in (1, 2, 4):
                z = numeral(n), f
                for _ in range({1: 1, 2: 0, 4: 4}[n]):
                    z = K, z
                self.assertEqual(nf((b, numeral(n))), nf(z))

    def test_obligations(self):
        b = source(32088994)

        def grammar():
            return generate(b, 3, 2, 700, True, 1, True, 3)

        g = grammar()
        self.assertEqual(check(b, g, 2, True), "miss")
        self.assertTrue(any(z not in g.forced for z in g.calls.values()))
        s = g.calls[g.functions[b, ()], N]
        fx = g.calls[s, F]
        for z in (s, fx, g.calls[fx, X]):
            g.forced.remove(z)
            self.assertIsNone(check(b, g, 2, True))
            g.forced.add(z)
        for table in ("factors", "captures", "pumps"):
            g = grammar()
            getattr(g, table).clear()
            self.assertIsNone(check(b, g, 2, True))
        g = grammar()
        key = next(k for k, v in g.captures.items() if v != k[1])
        g.captures[key] = (N,) * len(g.captures[key])
        self.assertIsNone(check(b, g, 2, True))

    def test_parity_and_capture(self):
        b = source(32113977)
        self.assertEqual(prove(b), "8-miss-miss")
        self.assertIsNone(prove(b, parity=False))
        self.assertIsNone(prove(source(24668623), shared=False))
        self.assertIsNone(prove(U))
        with self.assertRaises(ValueError):
            prove(0)

    def test_small(self):
        matched = 0
        for size in range(4, 18):
            for b in blc.generate("bits", size):
                # Exercise a separate unrolling and sharing configuration.
                for n in (2, 3):
                    try:
                        g = generate(b, 2, n, 400, True, width=2, fold=3)
                    except (Limit, RecursionError):
                        continue
                    tag = check(b, g, n, True, 2)
                    if tag:
                        for k in (n, n + 2, n + 6):
                            try:
                                v = output(b, k, limit=500)
                            except (TimeoutError, RecursionError, ValueError):
                                continue
                            if type(v) == int:
                                self.assertNotEqual(tag, "miss")
                                self.assertLessEqual(v, int(tag[3:]))
                                matched += 1
        self.assertGreater(matched, 5)
