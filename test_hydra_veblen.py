"""Finite projections for reports 342–344, including negative tests."""
import csv
import io
from itertools import product
from pathlib import Path
import random
import unittest

import blc
import gamma_steps as g
import hydra_frontier as frontier
import hydra_stack as hs
import hydra_projection as p
import hydra_veblen as h
from atlas import numeral
from epsilon import term
from test_epsilon import nf


def nu(tree, n):
    for _ in range(3):
        tree = hs.apply(tree, p.M)
    total = 0
    while tree[1]:
        tree, saved = hs.raw_step(tree, 3, 2, n)
        total += saved
    return total


class Projection(unittest.TestCase):
    def test_family(self):
        buf = io.StringIO()
        h.ledger(buf)
        results = Path(__file__).parent / "results"
        self.assertEqual(buf.getvalue(), (results / "hydra-veblen.csv").read_text())
        rows = list(csv.DictReader(buf.getvalue().splitlines()))
        with (results / "hydra-programs-317.csv").open() as f:
            old = {r["bits"]: r for r in csv.DictReader(f)
                   if r["depth"] == "3" and r["copies"] == "2"}
        self.assertEqual(sum(int(r["above_small_veblen"]) for r in rows), 6082374)
        self.assertEqual(sum(int(r["strict_above_small_veblen"]) for r in rows), 2102080)
        for r in rows:
            self.assertEqual(r["strict_above_small_veblen"], old[r["bits"]]["open"])
            self.assertEqual(r["I_at_zero_above_small_veblen"],
                             old[r["bits"]]["fails_zero_tail_open"])
        for t in frontier.frontier():
            self.assertEqual(h.hp.recognize(t).lower, "above_small_veblen")
        self.assertFalse(h.hp.recognize(h.hp.program(3, 1)).lower)
        self.assertFalse(h.hp.recognize(h.hp.program(4, 2)).lower)

    def test_strict_increment(self):
        self.assertEqual(nu(p.M, 2), 4)
        self.assertEqual(nu(hs.apply(p.M, p.M), 2), 16)
        self.assertEqual(nu(p.M, 3), 27)

    def test_rigid_arguments(self):
        # At Y=M and n=2 the projection to 16 repetitions is exact.
        m = numeral(2)
        s = term(r"\g\a\b\y.y g g a b y"), m
        chain = 0
        for _ in range(16):
            chain = 1, chain
        self.assertEqual(nf((((((s, 1), 0), m),),)), (((chain, m),),))
        # M^[k] A applied to B gives n^k iterations, with A and B rigid.
        for n in (2, 3, 4):
            t = 1
            for k in range(4):
                chain = 0
                for _ in range(n**k):
                    chain = 1, chain
                self.assertEqual(nf((((t, 0),),)), ((chain,),))
                t = numeral(n), t

    def test_bad_moves(self):
        c = p.Play(hs.initial(1, 3), 4, 2)
        with self.assertRaisesRegex(ValueError, "unavailable"):
            c.trim(3, p.TWO)
        with self.assertRaisesRegex(ValueError, "positive head"):
            c.fan(2)
        with self.assertRaisesRegex(ValueError, "insufficient"):
            c.fan(3, 4**257)
        c = p.Play(hs.initial(1, 4), 4, 2)
        with self.assertRaisesRegex(ValueError, "buffer"):
            c.fan(4)
        self.assertFalse(p.contains((1, (p.M, p.S)), (1, (p.S, p.M))))

    def test_launch(self):
        d = blc.parse("0001010101011000000000010101010110111101111011101101010101010")
        self.assertEqual(d, next(frontier.frontier()))
        for n in range(7, 18):
            self.assertEqual(frontier.core(d, n), hs.initial(n, 3))
            for j in (0, 1, n, 2*n):
                e = p.program([j])
                for _ in range(n):
                    e = hs.apply(p.M, e)
                for _ in range(4):
                    e = hs.apply(e, p.M)
                self.assertEqual(p.launch(n, j).tree, e)
        with self.assertRaises(ValueError):
            p.launch(6)

    def test_width(self):
        for x in (2, 3, 5, 10, 25):
            play = p.Play(hs.apply(p.program([0]), p.M), 7, x)
            tree = p.widen(play, 4)
            for a in [g.theta(1), g.theta(2), g.phi(g.ONE * 2, g.ZERO),
                      g.phi(g.ONE * x, g.ZERO), g.theta(x+1)]:
                self.assertTrue(frontier.embeds(h.encode(a).raw, tree))
            self.assertFalse(frontier.embeds(h.encode(g.theta(x+2)).raw, tree))
            self.assertEqual(play.counts["fan"], 7)
        # Exercise the actual child-count bound with x greater than n^n.
        x = 300
        operand = 0, (p.M,) * x
        c = p.Play(hs.apply(p.program([0]), operand), 4, x)
        p.widen(c, 4)
        c.trim(1, h.encode(g.theta(x+1)).raw)


class Ordinals(unittest.TestCase):
    def test_patterns(self):
        e, ga = g.theta(1), g.theta(2)
        w = g.phi(g.ONE)
        for a in (g.ONE, g.ONE*4, w, w+w, e, ga, g.phi(g.ONE, w),
                  g.phi(w, g.ONE), g.phi(g.ONE, g.ONE, w, g.ONE),
                  g.phi(ga, g.ZERO, g.ONE), g.phi(g.ONE, g.ZERO, g.ONE),
                  g.phi(g.ONE, g.ZERO, e + g.ONE), g.phi(e + g.ONE)):
            for x in (2, 3, 4):
                self.assertEqual(h.encode(a).value, a)
                z, _ = h.replay(a, x, js=(4, 2, 2, 0))
                self.assertEqual(z.value, g.step(a, x))

    def test_absorption(self):
        e = g.theta(1)
        # omega^epsilon_0 collapses to epsilon_0 inside a power step.
        a = g.phi(e + g.ONE)
        b, _ = h.replay(a, 3)
        self.assertEqual(b.value, e * 3)
        self.assertFalse(b.items[-1].atom)
        self.assertEqual(h.replay(b, 2)[0].value, g.step(e * 3, 2))
        # phi(Gamma_0, 0) collapses to its non-final slot.
        row = h.encode(g.theta(2), 1)
        z = h.Box((), 0, (row,), True)
        group = h.normalize(z)
        self.assertFalse(group.atom)
        self.assertEqual(group.value, g.theta(2))
        self.assertTrue(p.contains(z.raw, group.raw))

    def test_diagonal(self):
        for x in (2, 3, 5, 9, 16, 32):
            result, stats = h.diagonal(x, j=x)
            self.assertEqual(result.value, g.step(g.theta(x+1), x))
            self.assertEqual(stats["expand"], x)
            self.assertEqual(stats["repeat"], 7*x)
            self.assertEqual(stats["fan"], 2*x+8)

    def test_four_slots(self):
        w = g.phi(g.ONE)
        entries = (g.ZERO, g.ONE, g.ONE*2, w, w+g.ONE, g.theta(1))
        grid = {g.phi(*args) for args in product(entries, repeat=4)}
        self.assertEqual(len(grid), 1295)
        limits = 0
        for a in grid:
            for x in (2, 3):
                result, stats = h.replay(a, x, n=4, js=(2, 0))
                self.assertEqual(result.value, g.step(a, x))
                limits += stats["slot_limit"]
        self.assertEqual(limits, 688)

    def test_chained(self):
        rng = random.Random(114)

        def build(fuel):
            if not fuel or rng.random() < 0.45:
                return g.ONE * rng.randrange(3)
            arity = rng.randint(1, 4)
            return g.phi(*(build(fuel-1) for _ in range(arity))) + g.ONE * (rng.random() < .25)

        cases = 0
        for i in range(120):
            a = build(2) or g.theta(1+i%4)
            x = 2+i%2
            z = h.encode(a)
            for _ in range(9):
                if not a:
                    break
                self.assertEqual(z.value, a)
                z, _ = h.replay(z, x, n=4)
                a = g.step(a, x)
                self.assertEqual(z.value, a)
                cases += 1
        self.assertEqual(cases, 843)


if __name__ == "__main__":
    unittest.main()
