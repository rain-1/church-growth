"""Descent checks for notes 330-331. No complete D(6) run is claimed."""
from collections import Counter
from itertools import product
from pathlib import Path
import random
import tempfile
import unittest

import hydra_frontier as frontier
import hydra_guard as g
import hydra_reserve as hr
import hydra_stack as hs


def stress():
    """A low interior, an expensive grandchild and a deep 6."""
    t = hs.initial(6, 4)
    t = 1, (t,)
    t = 1, (t,)
    t = 0, (t, hs.initial(2, 2))
    for _ in range(6):
        t = hs.apply(t, hs.leaf(0))
    return t


class Guard(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.proof = g.checked()

    def test_table(self):
        ranks = self.proof.ranks
        self.assertEqual((len(ranks), max(ranks.values())), (2154, 58))
        self.assertEqual(g.verify(ranks), {
            "strict": 4787, "child": 189000, "grandchild": 196200,
            ("rise", 4, 1): 3156, ("rise", 4, 2): 2940, ("rise", 0, 1): 2079,
        })
        found = g.synthesize()
        self.assertEqual(found, ranks)
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)/"table.csv"
            hr.save(out, found)
            self.assertEqual(out.read_bytes(), g.TABLE.read_bytes())

    def test_reject(self):
        p = self.proof
        bad = dict(p.ranks)
        bad.pop(next(iter(bad)))
        with self.assertRaises(ValueError):
            g.Proof(bad)
        with self.assertRaises(ValueError):
            g.Proof(dict.fromkeys(p.ranks, 1))
        with self.assertRaises(ValueError):
            p.annotated(hs.initial(7, 3))
        with self.assertRaises(ValueError):
            p.annotated(hs.initial(1, 2))
        t = hs.initial(6, 3)
        s = p.annotated(t)
        with self.assertRaises(ValueError):
            p.advance(t, s, 0)
        with self.assertRaises(ValueError):
            p.advance(t, t, 6)

    def test_subtree_permission(self):
        t = 0, (hs.initial(1, 2), hs.leaf(9))
        q = (0, 0, 0)
        change = (1, ((q, 8),))
        with self.assertRaises(ValueError):
            hr.game_step(t, ("reserve", (1,), change))
        u = hr.game_step(t, ("subtree", (1,), change))
        self.assertEqual(hs.at(u, (1,)+q)[0], 8)
        self.assertEqual(hs.at(u, q)[0], 1)
        high = 0, ((9, t[1][0][1]), hs.leaf(9))
        with self.assertRaisesRegex(ValueError, "protected"):
            hr.game_step(high, ("subtree", (1,), change))
        with self.assertRaises(ValueError):
            hr.game_step(t, ("subtree", (1,), (1, ((q, 9),))))

    def trace(self, t, counts, limit, stats, proof=None):
        p = proof or self.proof
        s = p.annotated(t)
        for _ in range(limit):
            if not t[1]:
                break
            n = counts[g.phase(len(hs.head(t)))]
            u, v, actions = p.advance(t, s, n, stats)
            self.assertTrue(actions)
            self.assertEqual(hs.raw_step(t, 3, 2, n)[0], u)
            self.assertEqual(hr.replay(s, actions), v)
            g.fit(u, g.decorate(u, p.ranks), v, quiet=p.quiet)
            t, s = u, v
            stats["steps"] += 1
        return t

    def test_supports(self):
        for m in product((1, 2), repeat=5):
            cert = g.certify_six(m)
            self.assertEqual(cert is None, 1 not in m)
            if cert is not None:
                self.assertEqual(cert.quiet, m[4] == 1)
                self.trace(hs.initial(6, 3), m, 30, Counter(), cert)
        for i in range(5):
            m = [10**100]*5
            m[i] = 1
            self.assertIsNotNone(g.certify_six(m))
        self.assertIsNone(g.certify_six((6,)*5))
        for bad in ((1,)*4, (1, 0, 1, 1, 1), (True,)*5):
            with self.assertRaises(ValueError):
                g.certify_six(bad)

    def test_quiet(self):
        p = g.certify_six((6, 6, 6, 6, 1))
        t = 0, (hs.leaf(1), hs.leaf(0))
        for _ in range(6):
            t = hs.apply(t, hs.leaf(0))
        with self.assertRaisesRegex(ValueError, "phase-4 repetition"):
            p.advance(t, p.annotated(t), 2)
        t = 0, ((0, (hs.leaf(1),)), hs.initial(2, 2))
        for _ in range(5):
            t = hs.apply(t, hs.leaf(0))
        with self.assertRaisesRegex(ValueError, "waiting family"):
            p.advance(t, p.annotated(t), 1)
        self.trace(hs.initial(6, 3), (6, 6, 6, 6, 1), 45, Counter(), p)

    def test_guarded_boundaries(self):
        self.assertEqual(g.trigger_floors(self.proof.ranks), (19, 13, 13, 19))
        for i in range(5):
            p = g.checked(quiet=i == 4)
            for danger in (False, True):
                # Before a phase-i zero, design the residual's earlier
                # family. Hide a high 6 at phase 0 for tests i = 0,1,2.
                if i < 3:
                    t = hs.initial(6 if danger else 0, 3)
                    for j in reversed(range(i, 2)):
                        t = 1, (t,)
                    t = 1, (t, hs.leaf(0))
                else:
                    t = 0, (hs.leaf(int(danger)), hs.leaf(0))
                for _ in range(7+i):
                    t = hs.apply(t, hs.leaf(0))
                self.assertEqual(g.may_repeat(t, i, p), not danger)
            t = hs.initial(6, 3)
            s = p.annotated(t)
            for _ in range(50):
                n = 6 if g.may_repeat(t, i, p) else 1
                u, v, actions = p.advance(t, s, n)
                self.assertEqual(hr.replay(s, actions), v)
                t, s = u, v
        with self.assertRaises(ValueError):
            g.may_repeat(t, 4, self.proof)
        with self.assertRaises(ValueError):
            g.may_repeat(t, 5, self.proof)

    def test_crossings(self):
        self.assertEqual(self.proof.ranks[2, (1, 1, 3, 3)], 31)
        self.assertEqual(g.crossings(), [(11, 3), (10, 2), (9, 1), (8, 0), (7, 4)])

    def test_prefixes(self):
        stats = Counter()
        for prog in frontier.frontier():
            self.trace(frontier.core(prog, 6), (6,)*5, 30, stats)
        self.assertEqual(stats["steps"], 180)

    def carry(self, proof):
        stats = Counter()
        self.trace(hs.initial(6, 3), (6,)*5, 45, stats, proof)
        rng = random.Random(330)

        def side(d, layers):
            a = 0 if d < 3 else rng.randrange(7-g.phase(d))
            if not layers:
                return hs.leaf(a)
            return a, tuple(side(d+1, layers-1) for _ in range(rng.randrange(3)))

        for _ in range(1500):
            d = rng.randrange(3, 18)
            t = side(d, 0)
            for i in reversed(range(d)):
                t = hs.apply(t, side(i, 3))
            self.trace(t, (rng.randint(1, 5),)*5, 3, stats, proof)
        self.assertEqual(stats["steps"], 4545)
        return stats

    def test_carry(self):
        deferred = self.carry(g.Proof(self.proof.ranks, eager=False))
        self.assertEqual(deferred["split", 4], 62)
        self.assertEqual(deferred["bare"], 76)
        stats = self.carry(self.proof)
        self.assertEqual(stats["split", 0], 372)
        self.assertEqual(stats["split", 4], 2)
        self.assertEqual(stats["bare"], 80)
        self.assertEqual(stats["preempt"], 61)
        self.assertEqual(stats["checked_guard"], 94)
        self.assertEqual(stats["repeat_guard"], 152)

    def test_sleep_and_wake(self):
        stats = g.demo()
        self.assertEqual((stats["steps"], stats["moves"]), (542, 2442))
        self.assertEqual((stats["sleep"], stats["wake"]), (1, 1))
        eager = g.demo(True)
        self.assertEqual((eager["steps"], eager["moves"]), (542, 2451))
        self.assertEqual((eager["preempt"], eager["sleep"]), (1, 0))

    def test_deep_price_does_not_charge_inner_guard(self):
        # The 4 is three raw levels below the guard. The copied 1
        # keeps its raw price, so the 4 cannot cause a collision.
        p = self.proof
        t = 1, (hs.initial(4, 1),)
        t = 0, ((1, (t,)), hs.initial(1, 2))
        for _ in range(6):
            t = hs.apply(t, hs.leaf(0))
        s = p.annotated(t)
        q = g.path_in(t, (0,)*7)
        s = hs.splice(s, q, ((110, hs.at(s, q)[1]),))
        stats = Counter()
        u, v, actions = p.advance(t, s, 6, stats)
        self.assertEqual(stats["checked_guard"], 1)
        self.assertEqual(stats["sleep"], 0)
        self.assertEqual(hr.replay(s, actions), v)

    def test_blocked(self):
        p = self.proof
        t = stress()
        s = p.annotated(t)
        q = g.path_in(t, (0,)*7)
        s = hs.splice(s, q, ((207, hs.at(s, q)[1]),))
        with self.assertRaises(g.Blocked) as cm:
            p.advance(t, s, 6)
        self.assertEqual(cm.exception.args, (152, 207, 8, 8, 136, 400))
        # Discarding the expensive branch would give a bogus certificate.
        dormant = hs.splice(s, q, (hs.leaf(207),))
        with self.assertRaisesRegex(ValueError, "dormant"):
            p.advance(t, dormant, 6)


if __name__ == "__main__":
    unittest.main()
