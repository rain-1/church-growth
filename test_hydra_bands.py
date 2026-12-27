"""Regression checks for the all-threshold reserves and the height-eight theorem."""
from collections import Counter
from itertools import product
import random
import unittest

import hydra_bands as bands
import hydra_frontier as hf
import hydra_programs as src
import hydra_reserve as hr
import hydra_stack as hs


class Uniform(unittest.TestCase):
    def setUp(self):
        self.p = bands.certificate()

    def step(self, t, s, n, stats):
        u, v, actions = self.p.advance(t, s, n, stats)
        self.assertTrue(actions)
        self.assertEqual(u, hs.raw_step(t, 3, 2, n)[0])
        self.assertEqual(hr.replay(s, actions), v)
        stats["steps"] += 1
        return u, v

    def test_numeric_obligations(self):
        p = self.p
        self.assertEqual(len(p.ranks), 5832)
        # Compare with every possible old context by grouping the old minima.
        old1, old2 = {}, {}
        for (i, j, v, f), price in p.ranks.items():
            for old, key in ((old1, (v, f)), (old2, (j, v, f))):
                old[key] = min(price, old.get(key, price))
        for (v, u, w, a), b in p.ranks.items():
            self.assertGreaterEqual(b, max(v, u, w, a)*p.band+3*p.unit)
            l = a-1
            for key in [(v, u, w, l), (u, w, l, l), (w, l, l, v)]:
                self.assertLessEqual(p.price(key), b-p.unit)
            for f in range(p.h+1):
                if f:
                    self.assertLessEqual(p.price((l, l, v, f)), max(old1[v, f], b-p.unit))
                for g in range(1, p.h+1):
                    price = p.price((l, v, f, g))
                    if price > old2[v, f, g]:
                        self.assertLessEqual(price, min(b, a*p.band)-p.unit)

    def test_supports_and_frontier(self):
        self.assertIs(hf.certificate(8), self.p)
        self.assertTrue(self.p.valid())
        self.assertFalse(bands.Bands(9).valid())
        with self.assertRaises(ValueError):
            hf.certificate(9)
        with self.assertRaises(ValueError):
            bands.certify_eight((1, 0, 1, 1, 1))
        stats = Counter()
        for m in product((1, 2), repeat=5):
            self.assertIs(bands.certify_eight(m), self.p)
            t = hs.initial(8, 3)
            s = self.p.annotated(t)
            for _ in range(32):
                t, s = self.step(t, s, m[(len(hs.head(t))-3) % 5], stats)
        for prog in hf.frontier():
            self.assertEqual(hf.prefix(prog), 8)
            t = hf.core(prog, 8)
            s = self.p.annotated(t)
            for _ in range(40):
                t, s = self.step(t, s, 8, stats)
        self.assertEqual(stats["steps"], 1264)
        self.assertGreater(stats["split"], 0)

    def test_transfer(self):
        stats = bands.transfer()
        self.assertEqual(stats["moved"], 1)
        self.assertEqual(stats["ceiling", 2], 12)
        self.assertEqual(stats["split"], 2)
        with self.assertRaisesRegex(ValueError, "isolated"):
            bands.transfer(top=8)
        # This is a failure of the five bounds in a larger tree class.
        with self.assertRaisesRegex(ValueError, "cone") as err:
            bands.transfer(top=8, h=9)
        self.assertEqual(err.exception.args[0][-2:], (5, 2))

    def test_negative(self):
        t = hs.splice(hs.initial(8, 3), (0,)*3, ((8, (hs.leaf(1),)),))
        with self.assertRaisesRegex(ValueError, "isolated"):
            self.p.annotated(t)
        t = hs.initial(8, 3)
        s = self.p.annotated(t)
        broken = hs.splice(s, bands.pos((0, 0, 0), True), (hs.leaf(0),))
        with self.assertRaisesRegex(ValueError, "minimum"):
            self.p.advance(t, broken, 1)
        with self.assertRaises(ValueError):
            self.p.advance(t, s, 0)

    def test_first_iterators(self):
        # Build all five initial forests with three leaves.
        op = src.operator(3, 2)
        for forest, bound in [
            (((0, (0, 0)),), 1), ((((0, 0), 0),), 1),
            (((0, 0), 0), 2), ((0, (0, 0)), 2), ((0, 0, 0), 2),
        ]:
            t = op
            for sibling in forest:
                t = sibling, t
            for _ in range(4):
                t = t, 0
            self.assertEqual(hf.first_run((t,)), 3)
            self.assertEqual(len(hf.initial_forest((t,))), len(forest))
            self.assertEqual(hf.prefix((t,)), bound)
        counts = hf.counts(by_parts=True)
        self.assertEqual(counts[3, 2]+counts[3, 3], 453948)
        self.assertEqual(sum(counts.values()), sum(hf.counts().values()))

    def test_generated(self):
        rng = random.Random(338)
        stats = Counter()

        def gen(depth, n):
            a = 0 if depth < 3 else rng.randrange(8)
            if n == 0:
                return hs.leaf(a)
            sub = [gen(depth+1, n-1) for _ in range(rng.randrange(3))]
            return a, tuple(sorted(sub, reverse=True))

        for j in range(1500):
            d = rng.randrange(3, 19)
            t = gen(d, 0)
            for i in reversed(range(d)):
                a, ts = gen(i, 3)
                t = a, tuple(x for x in ts if x[0] >= t[0])+(t,)
            if j % 5 == 1:
                # The eight needs to come first to maintain sibling order.
                q = hs.head(t)[:2]
                a, children = hs.at(t, q)
                t = hs.splice(t, q, ((a, ((8, (hs.leaf(0),)),)+children),))
            s = self.p.annotated(t, uniform=j % 10 == 1)
            for _ in range(5):
                t, s = self.step(t, s, rng.randint(1, 4), stats)
        self.assertEqual(stats["steps"], 7500)
        self.assertGreater(stats["attached"], 0)


if __name__ == "__main__":
    unittest.main()
