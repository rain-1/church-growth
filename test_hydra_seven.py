"""Height seven, both kinds of gaps and the uniform local formula."""
from collections import Counter
from itertools import product
from pathlib import Path
import random
import tempfile
import unittest

import hydra_frontier as hf
import hydra_reserve as hr
import hydra_seven as seven
import hydra_stack as hs
import hydra_tokens as tokens


def under(t, count):
    for _ in range(count):
        t = hs.apply(t, hs.leaf(0))
    return t


def gap(p, v=0, w=0, older=2):
    a = 3 if p == 4 else 2
    parent = w, ((a, (hs.leaf(older),)), hs.leaf(a))
    u = w, (parent,)
    return under((v, (hs.leaf(w+1), u)), 4 if p == 4 else 5)


class Seven(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.proof = seven.certificate()

    def test_table(self):
        r = self.proof.ranks
        self.assertEqual((len(r), max(r.values())), (4894, 88))
        self.assertEqual(self.proof.checks, {
            "strict": 11712, "child": 806400, "grandchild": 827400,
            ("rise", 4, 1): 10100, ("rise", 4, 2): 9780, ("rise", 4, 3): 9500,
            ("rise", 0, 1): 7168, ("rise", 0, 2): 7456, ("rise", 1, 1): 5040,
            "ceiling": 1140, "direct": 6642, "slide": 1710, "equal sibling": 60,
            "q payment": 640, "z payment": 292, "v payment": 330, "monotone": 18,
            "senior": 826, "high cover": 40, "large argument": 18,
        })
        found = seven.synthesize()
        self.assertEqual(found, r)
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)/"ranks.csv"
            hr.save(out, found)
            self.assertEqual(out.read_bytes(), seven.TABLE.read_bytes())
        with self.assertRaises(TypeError):
            r[0, (0, 0, 0, 1)] = 999
        with self.assertRaises(ValueError):
            seven.Seven(dict.fromkeys(r, 1))

    def test_local_is_insufficient(self):
        self.assertIsNone(seven.synthesize(marks=(7, 0, 0, 0, 3), local=True))
        local = seven.synthesize(local=True)
        self.assertEqual(max(local.values()), 78)
        with self.assertRaises(ValueError):
            seven.verify(local)

    def test_local_formula(self):
        self.assertTrue(tokens.verify_offsets())
        for h in range(4, 8):
            self.assertEqual(set(tokens.check(h)), set(range(1, h-3)))

    def step(self, t, s, n, stats):
        u, v, moves = self.proof.advance(t, s, n, stats)
        self.assertTrue(moves)
        self.assertEqual(u, hs.raw_step(t, 3, 2, n)[0])
        self.assertEqual(v, hr.replay(s, moves))
        stats["steps"] += 1
        return u, v

    def test_frontier(self):
        self.assertIs(hf.certificate(7), self.proof)
        with self.assertRaises(ValueError):
            hf.certificate(hf.MAX_HEIGHT+1)
        with self.assertRaises(ValueError):
            self.proof.annotated(hs.initial(8, 3))
        with self.assertRaises(ValueError):
            seven.certify_seven((1, 1, 0, 1, 1))
        stats = Counter()
        for prog in hf.frontier():
            self.assertGreaterEqual(hf.prefix(prog), 7)
            t = hf.core(prog, 7)
            s = self.proof.annotated(t)
            for _ in range(36):
                t, s = self.step(t, s, 7, stats)
        self.assertEqual(stats["steps"], 216)
        self.assertPositive(stats, ("senior", 2), "freight", ("slide", 4))

    def test_supports(self):
        stats = Counter()
        for m in product((1, 2), repeat=5):
            self.assertIs(seven.certify_seven(m), self.proof)
            t = hs.initial(7, 3)
            s = self.proof.annotated(t)
            for _ in range(32):
                t, s = self.step(t, s, m[seven.phase(len(hs.head(t)))], stats)
        self.assertEqual(stats["steps"], 1024)

    def assertPositive(self, stats, *names):
        for name in names:
            self.assertGreater(stats[name], 0, name)

    def play(self, t, script):
        """Controlled legal prunings between fully replayed raw steps."""
        s = self.proof.annotated(t)
        stats = Counter()
        for d, n in script:
            path = hs.head(t)[:d]
            self.assertEqual(len(path), d)
            a, children = hs.at(t, path)
            s = hr.replay(s, [("prune", seven.pos(path, True)+(j,), 0)
                              for j in reversed(range(len(children)))])
            t = hs.splice(t, path, (hs.leaf(a),))
            t, s = self.step(t, s, n, stats)
        return stats

    def test_reads_through_both_gaps(self):
        for p, v, script in [
            (4, 0, [(7, 1), (9, 2), (8, 1), (8, 1), (8, 2), (8, 1), (9, 1)]),
            (0, 1, [(8, 1), (11, 1), (11, 2), (10, 1), (10, 2), (9, 1), (9, 2), (10, 1)]),
        ]:
            stats = self.play(gap(p, v), script)
            self.assertPositive(stats, ("split", p), ("gap", p, 1), ("read gap", p))
            with self.assertRaisesRegex(ValueError, "lost credit"):
                self.proof.annotated(gap(p, v, older=3))
            for w in range(3):
                stats = self.play(gap(p, w=w), [(7 if p == 4 else 8, 1)])
                self.assertEqual(stats["gap", p, w+1], 1)

    def test_two_transfers(self):
        for y in range(3, 7):
            q = 3, tuple(hs.leaf(i) for i in (y, 2, 2))
            t = under((1, (hs.leaf(0), (0, (q,)))), 5)
            script = [(8, 1), (11, 2), (10, 1), (13, 1), (13, 1), (13, 2), (12, 1)]
            stats = self.play(t, script)
            self.assertPositive(stats, ("fund", 4), ("retained", 4), ("slide", 4), ("gap", 0, 5))
            if y == 6:
                self.assertPositive(stats, ("senior", 2), "freight")

    def test_retained_suffix(self):
        # A phase-one head copies w with an earlier x=2 carrying a six.
        # Repeat one phase later with a doubled w. Both new positions
        # must retain the old payment at u.
        w = 0, ((2, (hs.leaf(6),)), (0, ((0, (hs.leaf(1),)),)))
        for depth in (6, 7):
            t = under(w, depth)
            s = self.proof.annotated(t)
            q = seven.pos((0,)*(depth-1))
            broken = hs.splice(s, q, ((seven.HIGH-1, hs.at(s, q)[1]),))
            with self.assertRaisesRegex(ValueError, "buried six"):
                self.proof.advance(t, broken, 1)
            stats = self.play(t, [(depth+3, 1)])
            self.assertPositive(stats, ("suffix", depth-4), ("freight", depth-4))

    def test_generated(self):
        for seed, limit, rejected in ((335, 5, 1370), (336, 6, 1332)):
            rng = random.Random(seed)
            stats = Counter()

            def gen(d, n):
                a = 0 if d < 3 else rng.randrange(min(limit, 7-seven.phase(d))+1)
                if n == 0:
                    return hs.leaf(a)
                sub = [gen(d+1, n-1) for _ in range(rng.randrange(3))]
                return a, tuple(sorted(sub, reverse=True))

            for j in range(2500):
                d = rng.randrange(3, 19)
                t = gen(d, 0)
                for i in reversed(range(d)):
                    a, ts = gen(i, 3)
                    t = a, tuple(x for x in ts if x[0] >= t[0])+(t,)
                # Only screen the starting state. Never discard an in-run failure.
                try:
                    s = self.proof.annotated(t, uniform=j % 2 == 1)
                except ValueError:
                    stats["rejected"] += 1
                    continue
                for _ in range(4):
                    t, s = self.step(t, s, rng.randint(1, 4), stats)
            self.assertEqual((stats["rejected"], stats["steps"]), (rejected, 4*(2500-rejected)))
            self.assertPositive(stats, ("slide", 0), ("slide", 4), ("retained", 0), ("retained", 4))
            if limit == 6:
                self.assertEqual(stats["retained suffix"], 50)


if __name__ == "__main__":
    unittest.main()
