"""Descent checks for note 327. The long source runs are only sampled."""
from collections import Counter
import random
from pathlib import Path
import tempfile
import unittest

import hydra_forcing as forcing
import hydra_frontier as frontier
import hydra_reserve as hr
import hydra_stack as hs


def example(high=False):
    """A reserved grandchild changes raw priority from 1 to 5."""
    t = 0, (hs.leaf(1),)
    if high:
        t = hs.apply(hs.initial(5, 1), t)
    raw = 0, (t, hs.initial(2, 2))
    for _ in range(5):
        raw = hs.apply(raw, hs.leaf(0))
    return raw


class Reserve(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.proof = hr.Proof(5, hr.load())

    def test_table(self):
        p = self.proof
        self.assertTrue(p.valid())
        self.assertEqual((len(p.ranks), max(p.ranks.values())), (744, 33))
        self.assertEqual(hr.verify(5, p.ranks), dict(
            strict=1412, child=28800, grandchild=30600,
            child_increases=1650, grandchild_increases=582))
        self.assertEqual(p, hr.discover(5))
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)/"table.csv"
            hr.save(out, p.ranks)
            self.assertEqual(out.read_bytes(), hr.TABLE.read_bytes())
            with out.open("a") as f:
                f.write(out.read_text().splitlines()[1]+"\n")
            with self.assertRaises(ValueError):
                hr.load(out)

    def test_reject(self):
        p = self.proof
        bad = dict(p.ranks)
        bad.pop(next(iter(bad)))
        self.assertFalse(hr.Proof(5, bad).valid())
        self.assertFalse(hr.Proof(5, dict.fromkeys(p.ranks, 1)).valid())
        with self.assertRaises(ValueError):
            p.annotated(hs.initial(6, 3))
        with self.assertRaises(ValueError):
            p.annotated(hs.initial(1, 2))
        raw = example(True)
        paint = p.annotated(raw)
        path = (0,)*7
        low = hs.splice(paint, path, (hs.leaf(1),))
        with self.assertRaises(ValueError):
            p.advance(raw, low, 5)
        with self.assertRaises(ValueError):
            hr.game_step(paint, ("lower", path, 1))
        with self.assertRaises(ValueError):
            hr.game_step(paint, ("reserve", hs.head(paint),
                         (1, (((0, 0), 8),))))
        low = 0, ((9, (hs.leaf(1),)), hs.leaf(9))
        # The proposed raise is below the trigger, but the old sibling
        # root ties the trigger, so promotion of its child is forbidden.
        with self.assertRaisesRegex(ValueError, "protected"):
            hr.game_step(low, ("reserve", (1,), (1, (((0, 0), 8),))))
        with self.assertRaises(ValueError):
            hr.game_step(low, ("reserve", (1,), (1, (((0,), 10),))))

    def trace(self, t, n, limit, stats):
        p = self.proof
        s = p.annotated(t)
        for _ in range(limit):
            if not t[1]:
                break
            u, v, actions = p.advance(t, s, n, stats)
            self.assertTrue(actions)
            self.assertEqual(hs.raw_step(t, 3, 2, n)[0], u)
            self.assertEqual(hr.replay(s, actions), v)
            self.assertTrue(hr.compatible(u, v, hr.minimum(u, 5, p.ranks)))
            t, s = u, v
            stats["steps"] += 1
        return t

    def test_two_payments(self):
        for high, key in [(False, "paid_in_copy"), (True, "covered_by_reserve")]:
            stats = Counter()
            self.trace(example(high), 5, 1, stats)
            self.assertEqual(stats[key], 1)
        p = self.proof
        q = p.ranks
        self.assertEqual([q[4, (j, 0, 0, 1)] for j in (0, 1)], [1, 5])
        self.assertEqual(q[0, (0, 0, 0, 2)], 9)
        self.assertEqual(hs.at(p.annotated(example(True)), (0,)*7)[0], 27)

    def test_replays(self):
        stats = Counter()
        for prog in frontier.frontier():
            self.trace(frontier.core(prog, 5), 5, 36, stats)
        for e in forcing.pending(forcing.witness()):
            self.trace(e.before, 5, 1, stats)
        self.assertEqual(stats["steps"], 250)
        rng = random.Random(327)

        def side(d, layers):
            a = 0 if d < 3 else rng.randrange(6-(d-3) % 5)
            if layers == 0:
                return hs.leaf(a)
            return a, tuple(side(d+1, layers-1) for _ in range(rng.randrange(3)))

        for _ in range(2500):
            d = rng.randrange(3, 18)
            t = side(d, 0)
            for i in reversed(range(d)):
                t = hs.apply(t, side(i, 3))
            self.trace(t, rng.randint(1, 5), 2, stats)
        self.assertEqual(stats["steps"], 5250)
        self.assertEqual(stats["covered_by_reserve"], 35)
        self.assertEqual(stats["paid_in_copy"], 25)
        for gap in range(4):
            self.assertGreater(stats["gap", gap], 0)

    def test_complete_control(self):
        stats = Counter()
        t = self.trace(hs.initial(5, 3), 1, 1000, stats)
        self.assertEqual((t, stats["steps"]), (hs.leaf(0), 969))


if __name__ == "__main__":
    unittest.main()
