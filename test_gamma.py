import io
from itertools import product
from pathlib import Path
import random
import unittest

import blc
from ait_replay import output
from atlas import numeral
from epsilon import SUCCESSOR, term
import gamma as g
import gamma_steps as o
import veblen_steps as old


def apply(t, *args):
    for x in args:
        t = t, x
    return t


def probe(t, path):
    # A node passes its folded children to the continuation. A leaf
    # discards the continuation. Read just the final node/leaf bit.
    visit = term(r"\g\k.k g")
    leaf = term(r"\k\f\x.x")
    k = term(r"\g\f\x.f x")
    for x in reversed(path):
        k = (((0, numeral(x)), k),)
    return output(apply(t, visit, leaf, k), limit=500_000)


# Independent lazy semantics of trees, using None as the leaf.
def unit(i):
    return None


def add(a, b):
    return a if b is None else lambda i: add(a, b(i))


def repeat(f, n, z):
    for _ in range(n):
        z = f(z)
    return z


def power(b):
    if b is None:
        return unit
    return lambda i: repeat(lambda z: add(z, power(b(i))), i, None)


def operate(m, a, w, b):
    if a is None:
        return w(b)

    def visit(t):
        if t is None:
            return b

        def branch(i):
            def base(z):
                return operate(m, a(i), w, z)

            def advance(z):
                return base(z) if m == 1 else operate(m - 1, z, base, z)

            return repeat(advance, i, lambda j: visit(t(j)))

        return branch

    return visit(b)


def node_at(tree, path):
    for i in path:
        if tree is None:
            return 0
        tree = tree(i)
    return int(tree is not None)


class Terms(unittest.TestCase):
    def test_examples(self):
        # Independent named spellings with let expanded only where indicated.
        h = r"(\g\b.b ((\j\t.j (\i.i (g i) (j t))) (\g\l\z.l (\i.g i l z))) b)"
        w = r"(\b\l.b (\g\z.l (\i.i (g i) z)) (\z.l (\i.z)))"
        last = r" (\l\z.l (\i.z)) (\g\x.x (g x) x) n n"
        sources = [
            r"\n.n (\a.a " + h + " " + w + " a)" + last,
            "let h=" + h + r" in \n.n (\p\g.h (\i\a.a p (g i) a)) h (\i." + w + ")" + last,
        ]
        for name, size, source in zip(g.FAMILIES, (198, 238), sources, strict=True):
            t = g.program(name)
            self.assertEqual(t, term(source))
            bits = blc.encode(t)
            self.assertEqual(len(bits), size)
            self.assertEqual(g.recognize(blc.parse(bits)).family, name)
            for x in (0, 1):
                self.assertEqual(output(t, x, limit=5_000_000), x)

    def test_small_calls(self):
        # The readout on heights one and two is x -> x^2 iterated x times,
        # then that whole function iterated x times. At two this gives 16
        # and a huge result. Only the first call is expanded.
        self.assertEqual(output(apply(g.UNIT, g.READ, numeral(2)), 2), 16)
        self.assertEqual(output(apply(g.LEAF, g.READ, numeral(2)), 3), 9)

    def test_one_branch(self):
        # Count internal nodes visited by the branch-1 readout, keeping
        # the same tree. This counts nodes, not beta contractions.
        counter = term(r"\s\g.s (g (\f\x.f x))"), SUCCESSOR

        def height(t):
            return output(apply(t, counter, numeral(0)), limit=3_000_000)

        lift = term(r"\h\p\g.h (\i\a.a p (g i) a)")
        self.assertEqual(height((g.DIAGONAL, g.UNIT)), 4)
        self.assertEqual(height(apply(g.UNIT, apply(lift, g.H, g.H), g.W, g.UNIT)), 58)
        two = (g.NODE, (g.UNIT,))
        b = g.LEAF
        for n in range(4):
            self.assertEqual(height(apply(two, g.H, g.W, b)), n * 4**n + 5 * (4**n - 1) // 3)
            b = g.NODE, (b,)

    def test_probes(self):
        # Use the actual builders under a branch-selecting handler.
        two = (g.NODE, (g.UNIT,))
        chains = [(g.LEAF, None), (g.UNIT, unit), (two, lambda i: unit)]
        samples = []
        for b, tree in chains:
            samples.append(((g.W, b), power(tree)))
            samples.append(((g.DIAGONAL, b), operate(1, tree, power, tree)))
        lift = term(r"\h\p\g.h (\i\a.a p (g i) a)")
        h = g.H
        for m in range(1, 5):
            samples.append((apply(g.UNIT, h, g.W, g.UNIT), operate(m, unit, power, unit)))
            h = apply(lift, g.H, h)
        for t, tree in samples:
            for depth in range(4):
                for path in product(range(3), repeat=depth):
                    self.assertEqual(probe(t, path), node_at(tree, path), (t, path))

    def test_archive(self):
        out = io.StringIO()
        g.write_csv(out, 5)
        self.assertEqual(out.getvalue(), Path(__file__).with_name("results").joinpath("gamma.csv").read_text())
        self.assertEqual(len(set(row.split(",")[-1] for row in out.getvalue().splitlines()[1:])), 128)

    def test_guards(self):
        for name in g.FAMILIES:
            for seed in ((0, 0), (0, (0, 0))):
                t = g.program(name, (0, (0, 0)), seed)
                self.assertEqual(g.recognize(t).seed.leaves, 2 if seed == (0, 0) else 3)
                for x in (0, 1):
                    self.assertEqual(output(t, x, limit=5_000_000), x)
            for factors in ((), (1,), ((0,),)):
                with self.assertRaises(ValueError):
                    g.program(name, factors)
        t = g.program()
        for bad in (g.UNIT, g.H, (t,), (t, g.LEAF), ((t[0][0], 1),),
                    (apply(0, g.DIAGONAL, g.LEAF, g.READ, 0, 0),),
                    (apply(0, g.DIAGONAL, g.UNIT, g.READ, g.LEAF, 0),),
                    (g.program("arity")[0], g.W)):
            self.assertIsNone(g.recognize(bad))


class Ordinals(unittest.TestCase):
    def test_normalization(self):
        zero, one = o.ZERO, o.ONE
        eps, gamma, next_level = map(o.theta, range(1, 4))
        for a in (eps, gamma, next_level):
            self.assertEqual(o.phi(a), a)
            self.assertEqual(o.phi(zero, a), a)
            if a != eps:
                self.assertEqual(o.phi(one, a), a)
            self.assertGreater(o.compare(o.phi(a, one), a), 0)
        self.assertEqual(o.phi(gamma, zero), gamma)
        self.assertEqual(o.phi(next_level, zero, zero), next_level)
        self.assertNotEqual(o.phi(eps, zero), eps)
        self.assertNotEqual(o.phi(gamma, zero, zero), gamma)
        # A higher-arity final argument can absorb the row only if all
        # preceding arguments are strictly smaller than that final argument.
        self.assertLess(o.compare(gamma, o.phi(gamma, gamma)), 0)
        self.assertLess(o.compare(next_level, o.phi(next_level, gamma)), 0)
        self.assertLess(o.compare(eps, gamma), 0)
        self.assertLess(o.compare(gamma, next_level), 0)

    def test_mixed_arities(self):
        rng = random.Random(334)
        pool = [o.ZERO, o.ONE, o.ONE * 2, o.theta(1), o.theta(2), o.theta(3)]
        for _ in range(900):
            args = tuple(rng.choice(pool[:80]) if rng.random() < 0.55 else o.ZERO
                         for _ in range(rng.randint(1, 6)))
            a = o.phi(*args)
            self.assertTrue(all(o.compare(b, a) <= 0 for b in args))
            self.assertTrue(all(o.compare(b, a) < 0 for b in a[0]))
            if a != o.ONE:
                u, v = o.step(a, 2), o.step(a, 3)
                self.assertLess(o.compare(u, v), 0)
                self.assertLess(o.compare(v, a), 0)
            if a not in pool:
                pool.append(a)

    def test_finite_rows(self):
        def convert(a):
            result = ()
            for j, b in a:
                result += o.phi(o.ONE * j, convert(b))
            return result
        for j in range(6):
            for arg in (old.ZERO, old.ONE, old.phi(0, old.ONE), old.phi(j + 1, ()) + old.ONE):
                a = old.phi(j, arg)
                for x in range(2, 6):
                    self.assertEqual(o.step(convert(a), x), convert(old.step(a, x)))
                    self.assertEqual(o.step(o.phi(o.phi(o.ONE), o.ZERO), x), o.phi(o.ONE * x, o.ZERO))

    def test_targets(self):
        for x in range(2, 8):
            low, high, sv = o.labels(x)
            self.assertEqual(o.step(o.theta(2), x), low)
            self.assertEqual(o.compare(low, high), -1)
            self.assertEqual(o.compare(high, o.theta(2)), -1)
            self.assertEqual(sv, o.theta(x + 1))
            self.assertLess(o.compare(sv, o.theta(x + 2)), 0)
        for m in range(1, 5):
            for row in (o.ONE, o.ONE * 2, o.phi(o.ONE), o.theta(1)):
                for b in (o.ZERO, o.ONE, o.phi(o.ONE)):
                    a = o.phi(row, *((o.ZERO,) * (m-1)), b)
                    u, v = o.step(a, 2), o.step(a, 3)
                    self.assertLess(o.compare(u, v), 0)
                    self.assertLess(o.compare(v, a), 0)
