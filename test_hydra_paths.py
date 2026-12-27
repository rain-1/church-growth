"""Directional path reserves and the reassessed 100-bit catalogue."""
from collections import Counter
import csv
from itertools import product
import random
import unittest

import hydra_frontier as hf
import hydra_nine as nine
import hydra_paths as paths
import hydra_programs as hp
import hydra_stack as hs


def labels(t, path=()):
    yield path, t[0]
    for i, sub in enumerate(t[1]):
        yield from labels(sub, path+(i,))


def direct(t, d):
    """Quadratic reference, using the actual least common ancestor."""
    def value(x, y, a):
        k = next((i for i, (b, c) in enumerate(zip(x, y)) if b != c), min(len(x), len(y)))
        i, j = len(x)-k, len(y)-k
        toll = sum(1+(d-2)*d*(r % d == 0) for r in range(i))
        return (d*d+1)*a-toll-d*j

    rows = dict(labels(t))
    return {x: max(value(x, y, a) for y, a in rows.items()) for x in rows}


class Geometry(unittest.TestCase):
    def test_paths(self):
        for d in range(2, 33):
            p = paths.Paths(10**100, d)
            self.assertTrue(p.valid())
            u = lambda i: paths.up(d, i)
            # Original and copied receivers, all residues relative to W.
            for k in range(d):
                for i in range(1, d):
                    self.assertLessEqual(u(k+i), u(k)+d*(2*d-1-i))
                    self.assertLessEqual(u(k)+d*i, u(k+2*d-1-i))
                self.assertLessEqual(u(k)+d*d, u(k+1)+p.weight)
            # Each old intermediate must beat the first new link.
            for b in range(1, d):
                self.assertLess(u(b), d*(d-1))
                self.assertLess(d*(d-b), p.weight)
                for i in range(1, d):
                    old = u(b-i) if b >= i else (i-b)*d
                    self.assertLess(old, u(d-i))
            self.assertEqual(p.cap, p.unit*p.weight*p.h)

    def test_linear_field(self):
        rng = random.Random(341)
        for d in range(2, 10):
            p = paths.Paths(13, d)
            for _ in range(8):
                t = hs.leaf(rng.randrange(14))
                for i in reversed(range(2*d+5)):
                    left = tuple(hs.leaf(rng.randrange(14) if i+1 >= d else 0)
                                 for _ in range(rng.randrange(4)))
                    t = (rng.randrange(14) if i >= d else 0), left+(t,)
                self.assertEqual(dict(labels(p.field(t))), direct(t, d))

    def test_negative(self):
        for args in [(0,), (2, 1), (False,), (3, 2.5)]:
            with self.assertRaises(ValueError):
                paths.Paths(*args)
        p = paths.Paths(9)
        for t in (hs.initial(10, 3), hs.initial(1, 2)):
            with self.assertRaises(ValueError):
                p.annotated(t)
        t = hs.initial(9, 3)
        s = p.annotated(t)
        with self.assertRaises(ValueError):
            p.advance(t, s, 0)
        broken = hs.splice(s, p.pos((0,)*3, True), (hs.leaf(0),))
        with self.assertRaisesRegex(ValueError, "underfunded"):
            p.advance(t, broken, 9)
        with self.assertRaisesRegex(ValueError, "padding"):
            p.fit(t, s[1][0])
        with self.assertRaisesRegex(ValueError, "root-only"):
            paths.replay(s, [("subtree", hs.head(s), (1, ()))])


class Simulation(unittest.TestCase):
    def step(self, p, t, s, n, stats):
        v, r, moves = p.advance(t, s, n, stats)
        self.assertTrue(moves)
        self.assertEqual(v, hs.raw_step(t, p.d, p.d-1, n)[0])
        self.assertEqual(r, paths.replay(s, moves))
        return v, r

    def test_small_complete(self):
        for d in range(2, 6):
            p = paths.Paths(3, d)
            t = hs.initial(p.h, d)
            s = p.annotated(t)
            stats = Counter()
            while t[1]:
                t, s = self.step(p, t, s, 1, stats)
            self.assertEqual(t, hs.leaf(0))
            if d == 3:
                self.assertEqual(stats["steps"], 24)

    def test_nine(self):
        p = hf.certificate(9)
        self.assertEqual(p, paths.Paths(9))
        self.assertTrue(hf.certificate(10**40).valid())
        stats = Counter()
        for prog in hf.frontier():
            self.assertEqual(hf.prefix(prog), float("inf"))
            t = hf.core(prog, 9)
            s = p.annotated(t)
            for _ in range(32):
                t, s = self.step(p, t, s, 9, stats)
        for m in product((1, 2), repeat=5):
            t = hs.initial(9, 3)
            s = p.annotated(t)
            for _ in range(24):
                t, s = self.step(p, t, s, m[(len(hs.head(t))-3) % 5], stats)
        self.assertEqual(stats["steps"], 960)
        self.assertGreater(stats["split"], 0)

    def test_transfer(self):
        with self.assertRaisesRegex(ValueError, "cone") as err:
            nine.transfer(legacy=True)
        _, path, j, k = err.exception.args[0]
        self.assertEqual((len(path), j, k), (21, 5, 2))
        self.assertEqual(nine.transfer()["steps"], 9)

    def test_generated(self):
        rng = random.Random(340)
        for d in range(2, 9):
            stats = Counter()

            def gen(i, k):
                return (0 if i < d else rng.randint(0, p.h),
                        tuple(gen(i+1, k-1) for _ in range(rng.randrange(3) if k else 0)))
            for j in range(320):
                p = paths.Paths(rng.choice((4, 9, 13, 31, 100, 10**20)), d)
                depth = rng.randint(d, d+8)
                t = gen(depth, 0)
                for i in reversed(range(depth)):
                    a, ts = gen(i, 3)
                    t = a, ts+(t,)
                s = p.annotated(t, uniform=j % 5 == 1)
                for _ in range(6):
                    t, s = self.step(p, t, s, rng.randint(1, 4), stats)
            self.assertEqual(stats["steps"], 1920)
            self.assertGreater(stats["root raises"], 0)
            if d >= 3:
                self.assertGreater(stats["split"], 0)
                self.assertGreater(stats["retained pair"], 0)


class Consequences(unittest.TestCase):
    def test_width(self):
        for n in (5, 6):
            lo, hi, k = nine.width_prefix(n)
            exact = nine.wave.counts(n, n).copies
            self.assertLessEqual(lo*10**k, exact)
            self.assertLessEqual(exact, hi*10**k)
        lo, hi, k = nine.width_prefix(9)
        for v in lo, hi:
            self.assertEqual((len(str(v))+k, str(v)[:16]), (369693110, "1326914471814096"))

    def test_archive(self):
        changed = Counter()
        left = Counter()
        old = hp.OUT.with_name("hydra-programs-317.csv")
        with old.open() as a, hp.OUT.open() as b:
            for prev, now in zip(csv.DictReader(a), csv.DictReader(b), strict=True):
                d, c, size = (int(prev[key]) for key in ("depth", "copies", "bits"))
                if c == d-1:
                    for before, after in [("open", "strict"), ("fails_zero_tail_open", "I_at_zero")]:
                        k = int(prev[before])
                        changed[d, c, after] += k
                        prev[before], prev[after] = "0", str(int(prev[after])+k)
                self.assertEqual(prev, now)
                left[d, c] += int(now["open"])+int(now["fails_zero_tail_open"])
                if size < 76:
                    self.assertEqual(int(now["open"])+int(now["fails_zero_tail_open"]), 0)
        self.assertEqual(changed, Counter({(3, 2, "strict"): 2102080, (3, 2, "I_at_zero"): 3980294,
                                           (4, 3, "strict"): 1942, (4, 3, "I_at_zero"): 2733}))
        self.assertEqual(left, Counter({(4, 2): 125971, (5, 2): 152}))
        self.assertEqual(hp.recognize(hp.program(4, 2)).result, "open")


if __name__ == "__main__":
    unittest.main()
