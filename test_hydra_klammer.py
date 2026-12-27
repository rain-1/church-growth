"""Audit of sparse Veblen positions, their hydra compiler and the launch."""
from collections import Counter
import csv
import io
from itertools import product
from pathlib import Path
import random
import unittest

import blc
import gamma_steps as g
import hydra_frontier as hf
import hydra_klammer as h
import hydra_programs as hp
import hydra_stack as hs
import klammer as k
from atlas import numeral
from test_epsilon import nf


def samples():
    rng = random.Random(347)

    def build(d):
        if not d or rng.randrange(5) == 0:
            return rng.choice((k.ZERO, k.ONE, k.ONE*2, k.OMEGA, k.OMEGA+k.ONE,
                               k.SV, k.LV, k.landmark(0), k.landmark(2)))
        p = build(d-1) or k.ONE
        a = build(d-1) or k.ONE
        b = build(d-1) if rng.random() < .5 else k.ZERO
        r = rng.randrange(4)
        slots = [(p, a)]
        if k.compare(p, k.ONE) > 0 and rng.random() < .3:
            slots.append((k.ONE, build(0) or k.ONE))
        return k.symbol(r, slots, b) + (k.ONE if rng.random() < .15 else k.ZERO)

    for _ in range(250):
        yield build(2) or k.ONE


class Arithmetic(unittest.TestCase):
    def test_conservative_extension(self):
        w = g.phi(g.ONE)
        entries = (g.ZERO, g.ONE, g.ONE*2, w, w+g.ONE, g.theta(1))
        grid = {g.phi(*args) for args in product(entries, repeat=4)}
        for a in grid:
            for x in (2, 3):
                self.assertEqual(k.step(k.from_finite(a), x), k.from_finite(g.step(a, x)))
        self.assertEqual(k.from_finite(g.theta(1)), k.landmark(0))
        for x in range(2, 11):
            self.assertEqual(k.step(k.SV, x), k.from_finite(g.theta(x+1)))
            # SV times omega^omega uses exactly the continuation in note 344.
            old = k.symbol(0, tail=k.SV+k.OMEGA)
            self.assertEqual(k.step(old, x), k.symbol(0, tail=k.SV+k.ONE*x))

    def test_absorption(self):
        for r in range(4):
            t = k.landmark(r + 1)
            self.assertEqual(k.theta(r, t), t)
            self.assertEqual(k.symbol(r, ((k.ONE, t),)), t)
            self.assertEqual(k.symbol(r, ((t, k.ONE),), k.ONE)[0].level, r)
            self.assertGreater(k.compare(k.theta(r, t+k.ONE), t), 0)
            self.assertLess(k.compare(k.theta(r, k.OMEGA), t), 0)
            self.assertEqual(k.symbol(r+1, tail=t), t)
            self.assertEqual(k.symbol(r+1), k.ONE)
        with self.assertRaises(ValueError):
            k.symbol(1, ((k.ONE, k.ONE), (k.OMEGA, k.ONE)))
        with self.assertRaises(ValueError):
            k.symbol(2, ((k.ZERO, k.ONE),))

    def test_landmark_branches(self):
        for r in range(7):
            a = k.ONE
            for x in range(1, 8):
                a = k.symbol(r, tail=a)
                if x > 1:
                    self.assertEqual(k.step(k.landmark(r), x), a)
        # At x=2 a limit can land exactly on SV. The strict barrier uses x>=3.
        above = k.theta(0, k.OMEGA+k.ONE)
        self.assertEqual(k.step(above, 2), k.SV)
        self.assertGreater(k.compare(k.step(above, 3), k.SV), 0)

    def test_barriers(self):
        old = k.symbol(0, tail=k.SV+k.OMEGA)
        barriers = [k.OMEGA, k.landmark(0), k.SV, old, k.LV, k.landmark(2)]
        boundary = [k.symbol(0, ((k.ONE, k.ONE),), k.SV+k.ONE),
                    k.theta(0, k.OMEGA+k.ONE), k.theta(1, k.ONE*2)]
        for t in barriers:
            boundary.extend([t+t, t+k.OMEGA, k.symbol(0, tail=t+k.ONE)])
        for a in [*boundary, *samples()]:
            if k.successor(a):
                continue
            b = k.step(a, 3)
            c = k.step(a, 4)
            self.assertLess(k.compare(b, c), 0)
            self.assertLess(k.compare(c, a), 0)
            for t in barriers:
                if k.compare(t, a) < 0:
                    self.assertLess(k.compare(t, b), 0)


class Compile(unittest.TestCase):
    def test_chains(self):
        costs = Counter()
        for i, a in enumerate(samples()):
            z = h.encode(a, compact=i % 3 != 0)
            for _ in range(3):
                if not a:
                    break
                x = 2 + i % 2
                z, c = h.replay(z, x, n=4)
                costs.update(c)
                a = k.step(a, x)
                self.assertEqual(z.value, a)
        self.assertEqual(costs["ordinal_step"], 725)
        self.assertEqual(costs["position"], 2191)
        self.assertEqual(costs["diagonal"], 555)
        for label in range(2, 6):
            self.assertGreater(costs[f"fire_{label}"], 0)

    def test_through_positions(self):
        for level in range(5):
            for compact in (True, False):
                z = h.encode(k.landmark(level), compact=compact)
                for _ in range(4):
                    z, stats = h.replay(z, 2, n=4)
                    self.assertTrue(stats["ordinal_step"])
        # A step at a limit position uses x+1, at an entry it uses x.
        a = k.symbol(0, ((k.OMEGA, k.OMEGA),))
        z, _ = h.replay(a, 3)
        self.assertEqual(z.value, k.symbol(0, ((k.OMEGA, k.ONE*3), (k.ONE*4, k.ONE))))

    def test_absorbed_position(self):
        # The previous value used in the seed collapses to the position.
        for r in range(3):
            t = k.landmark(r + 1)
            a = k.symbol(r, ((t, k.ONE),), k.ONE)
            z, _ = h.replay(a, 2)
            self.assertEqual(z.value, k.step(a, 2))
            self.assertEqual(h.replay(z, 2)[0].value, k.step(z.value, 2))

    def test_launch(self):
        for n in range(5, 16):
            for height in (n, n*n):
                for level in (0, height-5):
                    p = h.launch(n, level, height)
                    z = h.encode(k.landmark(level)).raw
                    for _ in range(n):
                        z = hs.apply(h.M, z)
                    for _ in range(3):
                        z = hs.apply(z, h.M)
                    self.assertEqual(p.tree, z)
                    self.assertEqual(p.counts, {"trim": 9, "expand": 4, "repeat": 4, "fan": 1})
        self.assertEqual(h.launch(4, height=16).counts["expand"], 4)
        for n in (5, 6, 8, 24, 61):
            _, c = h.replay(k.landmark(n-5), n, n)
            self.assertEqual(c[f"fire_{n-3}"], n)
            self.assertEqual(c["fan"], 2*n+1)
            self.assertEqual(c["repeat"], 6*n)
        with self.assertRaises(ValueError):
            h.launch(6, 2)
        with self.assertRaises(ValueError):
            h.launch(4)

    def test_ledger(self):
        buf = io.StringIO()
        h.ledger(buf)
        results = Path(__file__).parent / "results"
        self.assertEqual(buf.getvalue(), (results / "hydra-klammer.csv").read_text())
        rows = [list(map(int, row)) for row in list(csv.reader(buf.getvalue().splitlines()))[1:]]
        totals = list(map(sum, zip(*rows)))
        self.assertEqual(totals[1:], [2684605, 905138, 3397769, 1196942])
        for bits, l, sl, q, sq in rows:
            bounds = hf.counts(bits) - hf.counts(bits-1)
            self.assertEqual(l, bounds[1])
            self.assertEqual(l+q, sum(bounds.values()))
        for mode in ("power", "square"):
            t = hp.program(3, 2, mode)
            strict = ((t[0], 0),)
            self.assertEqual(len(blc.encode(strict)), 69)
            self.assertTrue(hp.recognize(strict).strict)
            self.assertEqual(nf((strict, numeral(0))), numeral(0))
            self.assertEqual(hp.recognize(strict).klammer_level(6), 31)
        self.assertEqual(hp.recognize(hp.program(3, 2)).klammer_level(6), 1)
        self.assertIsNone(hp.recognize(hp.program(3, 3)).klammer_level(6))


if __name__ == "__main__":
    unittest.main()
