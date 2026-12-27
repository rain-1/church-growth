"""Finite certificate and descent replays for notes 332-334."""
from collections import Counter
from itertools import product
from pathlib import Path
import random
import tempfile
import unittest

import hydra_frontier as frontier
import hydra_guard as g
import hydra_reserve as hr
import hydra_six as six
import hydra_stack as hs
from test_hydra_guard import stress


def gap(w, older):
    # A numerical phase-1 parent with an earlier phase-2 child of
    # label w+1. The other phase-2 child has retained the older branch.
    t = w, ((2, (hs.leaf(older),)), hs.leaf(2))
    t = w, (t,)
    t = 0, (hs.leaf(w+1), t)
    for _ in range(4):
        t = hs.apply(t, hs.leaf(0))
    return t


class Inheritance(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.proof = six.certificate()

    def test_table(self):
        r = self.proof.ranks
        self.assertEqual((len(r), max(r.values())), (2154, 59))
        self.assertEqual(six.verify(r), {
            "strict": 4787, "child": 189000, "grandchild": 196200,
            ("rise", 4, 1): 3156, ("rise", 4, 2): 2940, ("rise", 0, 1): 1911,
            "future": 494, "endowment": 16, "large": 6, "small": 3,
        })
        found = six.synthesize()
        self.assertEqual(found, r)
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)/"table.csv"
            hr.save(out, found)
            self.assertEqual(out.read_bytes(), six.TABLE.read_bytes())
        # The old table satisfies the old inequalities and fails the new ones.
        with self.assertRaisesRegex(ValueError, "future charge"):
            six.Six(hr.load(g.TABLE))
        with self.assertRaises(ValueError):
            six.Six(dict.fromkeys(r, 1))
        with self.assertRaises(TypeError):
            r[0, (0, 0, 0, 1)] = 100

    def trace(self, t, counts, limit, stats):
        p = self.proof
        s = p.annotated(t)
        for i in range(limit):
            if not t[1]:
                break
            n = counts(g.phase(len(hs.head(t))), i)
            u, v, actions = p.advance(t, s, n, stats)
            self.assertEqual(u, hs.raw_step(t, 3, 2, n)[0])
            self.assertTrue(actions)
            self.assertEqual(hr.replay(s, actions), v)
            stats["moves"] += len(actions)
            stats["steps"] += 1
            t, s = u, v
        return t

    def test_supports(self):
        for m in product((1, 2), repeat=5):
            self.assertIs(six.certify_six(m), self.proof)
            self.trace(hs.initial(6, 3), lambda r, i: m[r], 32, Counter())
        self.assertIs(six.certify_six((10**100,)*5), self.proof)
        with self.assertRaises(ValueError):
            six.certify_six((6, 0, 6, 6, 6))

    def test_frontier(self):
        self.assertIs(frontier.certificate(6), self.proof)
        stats = Counter()
        for prog in frontier.frontier():
            self.assertGreaterEqual(frontier.prefix(prog), 6)
            # Structural controls at common index 6, including the
            # doubled-seed shape. These runs test the raw structure.
            self.trace(frontier.core(prog, 6), lambda r, i: 6, 34, stats)
        self.trace(hs.initial(6, 3), lambda r, i: 6, 45, stats)
        self.assertEqual(stats["steps"], 249)
        with self.assertRaises(ValueError):
            frontier.certificate(frontier.MAX_HEIGHT+1)
        with self.assertRaises(ValueError):
            self.proof.annotated(hs.initial(7, 3))

    def test_unit(self):
        stats = Counter()
        t = self.trace(hs.initial(6, 3), lambda r, i: 1, 30000, stats)
        self.assertEqual((t, stats["steps"]), (hs.leaf(0), 28389))

    def test_handoff(self):
        self.assertEqual([six.handoff(f) for f in (1, 2, 3)],
                         [(150, 24), (174, 48), (174, 80)])
        for w in range(3):
            # The same high older sibling in unbudgeted paint is unsafe.
            with self.assertRaisesRegex(ValueError, "lost credit"):
                self.proof.annotated(gap(w, w+3))

    def test_gaps(self):
        for w in range(3):
            stats = Counter()
            self.trace(gap(w, w+2), lambda r, i: 2 if i in (3, 7) else 1, 150, stats)
            self.assertGreater(stats["ceiling", w+1], 0)
            self.assertGreater(stats["split", 4], 0)
            self.assertEqual(stats["sleep"]+stats["wake"], 0)

    def test_ancestry(self):
        t = stress()
        s = self.proof.annotated(t)
        q = g.path_in(t, (0,)*7, True)
        bad = hs.splice(s, q, ((207, hs.at(s, q)[1]),))
        # The old stress test was a compatible local paint with no
        # certificate of the required history.
        g.fit(t, g.decorate(t, self.proof.ranks, True), bad, stacked=True)
        with self.assertRaisesRegex(ValueError, "ceiling"):
            self.proof.advance(t, bad, 6)
        self.trace(t, lambda r, i: 6, 1, Counter())
        with self.assertRaisesRegex(ValueError, "descendant"):
            self.proof.annotated(hs.splice(hs.initial(6, 3), (0,)*3,
                                            ((6, (hs.leaf(1),)),)))
        with self.assertRaisesRegex(ValueError, "order"):
            self.proof.annotated(
                hs.splice(hs.initial(1, 3), (0,)*3, ((1, (hs.leaf(0), hs.leaf(1))),)))

    def test_generated(self):
        rng = random.Random(333)
        stats = Counter()

        def general(d, layers):
            a = 0 if d < 3 else rng.randrange(min(5, 6-g.phase(d))+1)
            if not layers:
                return hs.leaf(a)
            sub = (general(d+1, layers-1) for _ in range(rng.randrange(3)))
            return a, tuple(sorted(sub, reverse=True))

        for _ in range(2500):
            d = rng.randrange(3, 19)
            t = general(d, 0)
            for i in reversed(range(d)):
                a, ts = general(i, 3)
                t = a, tuple(x for x in ts if x[0] >= t[0])+(t,)
            # Screen only the initial state. Never discard an in-run failure.
            try:
                self.proof.annotated(t)
            except ValueError:
                stats["rejected"] += 1
                continue
            self.trace(t, lambda r, j: rng.randint(1, 4), 4, stats)

        self.assertEqual((stats["rejected"], stats["steps"]), (630, 7480))
        self.assertEqual((stats["fund"], stats["retained"], stats["slide"]), (41, 8, 64))


if __name__ == "__main__":
    unittest.main()
