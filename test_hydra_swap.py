"""Direct head calculations and finite certificate checks for notes 368–370."""
from collections import Counter
import itertools
import unittest

import blc
from atlas import numeral
from hydra_programs import operator, program
from hydra_swap import (classify, decide, ladder, ladder_program, replay,
                        two_copy_cost, unit_clear, unit_table)


def step(h, args, c, t):
    """Literal X-head contractions on a spine in reading order."""
    if h == 0:
        f, h, *args = args
        for _ in range(t):
            h = f, h
    else:
        a, b, y, *tail = args
        h, args = y, [h-1]*c + [b, a, y] + tail
    while isinstance(h, tuple):
        h, u = h
        args.insert(0, u)
    return h, args


def expand(z, c, t):
    if isinstance(z, tuple):
        return expand(z[0], c, t), expand(z[1], c, t)
    m = numeral(t)
    for _ in range(z):
        m = blc.subst(operator(3, c, order=(2, 1))[0], m)
    return m


def apps(f, args):
    for x in args:
        f = f, x
    return f


class SwapTests(unittest.TestCase):
    def test_literal_heads(self):
        for c, t, h in itertools.product(range(2, 7), (1, 2, 3), (0, 1, 2)):
            args = [(1, 2), 3, 0, (0, 1)]
            values = [expand(x, c, t) for x in args]
            term = expand(h, c, t)
            for _ in range(2 if h == 0 else 3):
                term = blc.subst(term[0], values.pop(0))
            new, rest = step(h, args, c, t)
            self.assertEqual(apps(term, values),
                             apps(expand(new, c, t), [expand(x, c, t) for x in rest]))

    def test_reduce_height(self):
        for c, h, t in itertools.product((2, 3), range(3, 21), range(2, 9)):
            k = 2*h-1 if c == 3 else 3*t+2 if h == 3 else 3*h-4
            x, args = h, [0]*3
            for _ in range(k):
                x, args = step(x, args, c, t)
            self.assertEqual((x, args[:3]), (2, [0]*3), (c, h, t))

    def test_unit(self):
        self.assertEqual(Counter(k[0] for k in unit_table()), {0:125, 1:50, 2:34, 3:37})
        for state, pair in unit_table().items():
            h, *args = state
            for _ in range(4000):
                if len(args) == 2:
                    break
                h, args = step(h, args, 2, 1)
            self.assertEqual((h, *args), (*pair, state[3]))
        self.assertEqual(unit_clear(2, 0, 0, 0), (1, 0, 0))
        self.assertEqual(unit_clear(3, 0, 0, 0), (0, 2, 0))
        self.assertIsNone(unit_clear(10000, 0, 0, 0))

    def test_exact_cost(self):
        for r, n, length in itertools.product((2, 3, 4, 7, 16), (2, 4, 6, 8, 12),
                                              (2, 4, 6, 10, 26)):
            self.assertEqual(replay(2, 2, {3:r, 4:n, 6:length}), two_copy_cost(r, n, length))

    def test_more_copies(self):
        for c, r, n, k, length in itertools.product(range(3, 9), (2, 5), (2, 4, 8),
                                                    (2, 4), (2, 6, 12)):
            powers = {c+1:r, c+2:n, 2*c+1:k, 2*c+2:length}
            steps, growth = replay(c, 2, powers)
            self.assertGreater(steps, 0)
            self.assertGreater(growth, 0)

    def test_sources(self):
        for c in range(1, 10):
            regular = blc.encode(program(3, c))
            swapped = blc.encode(program(3, c, order=(2, 1)))
            shifted = blc.encode(ladder_program(c))
            self.assertEqual(len(shifted), 58+7*c)
            for n in range(1, 8):
                self.assertEqual(decide(regular, n), "unknown")
                self.assertEqual(decide(swapped, n), classify(c, n, n))
                self.assertEqual(decide(shifted, n), ladder(c, n, n))
        self.assertEqual(decide(blc.encode(ladder_program(3)), 2), "whnf-diverges")

    def test_pair_actions(self):
        # Finite specializations of 371. Fix the same even k in each
        # invocation of (1). With a homogeneous prefix action, F_i(b)
        # is the action of i on a tail acting by the single color b.
        for k in (2, 4, 6, 8, 10):
            table = {(0, 0): 0}

            def entry(i, b):
                if i == 0:
                    return b
                z = i-1
                for _ in range(k):
                    z = table[b, z]
                return z

            for m in range(1, 30):
                for b in range(m):
                    table[m, b] = entry(m, b)
                for i in range(m+1):
                    table[i, m] = entry(i, m)
                self.assertEqual(table[m, 0], m-1)
                self.assertEqual(table[m, m-1], 0)
                self.assertEqual(table[m, m], m-1)
                for i in range(1, m+1):
                    self.assertLess(table[i, m], m)
                    self.assertLess(table[m, i], m)
            for pairs in itertools.product(range(8), repeat=4):
                z = 0
                for i in pairs:
                    z = table[i, table[i, z]]
                self.assertEqual(z, 0)

    def test_scope(self):
        self.assertEqual(classify(2, 10**80, 2), "whnf-diverges")
        self.assertEqual(classify(2, 3, 3), "unknown")
        self.assertEqual(classify(3, 2, 2), "unknown")
        self.assertEqual(classify(4, 2, 2), "whnf-diverges")
        self.assertEqual(classify(4, 4, 4), "unknown")
        self.assertEqual(ladder(3, 2, 2), "whnf-diverges")
        self.assertEqual(ladder(3, 3, 2), "unknown")
        for c in (2, 3):
            p = program(3, c, order=(2, 1))
            self.assertEqual(len(blc.encode(p)), 47+7*c)
            with self.assertRaises(ValueError):
                classify(c, 2, 0)


if __name__ == "__main__":
    unittest.main()
