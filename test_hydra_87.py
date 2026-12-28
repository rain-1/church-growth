"""Cross-check the independent expression replay against the tree compiler."""
import unittest

import blc
import hydra_87 as c
import hydra_klammer as h
import hydra_stack as hs
import klammer as k
import verify_87 as v
from epsilon import term
from test_hydra_klammer import samples


def expression(tree):
    value, children = tree
    for child in children:
        value = expression(child), value
    return value


class Closed(unittest.TestCase):
    def test_literal(self):
        self.assertEqual(blc.encode(term(c.SOURCE)), v.BITS)
        self.assertEqual(v.expose(), v.app(16, 0, 0, 0))
        for bad in (v.BITS[:-1], v.BITS + "0", "10", "0", "0011", "x"):
            with self.assertRaises(ValueError):
                v.parse(bad)
        for i in range(87):
            bad = v.BITS[:i] + str(1 - int(v.BITS[i])) + v.BITS[i+1:]
            with self.assertRaises(ValueError):
                v.expose(bad)

    def test_wiki_82(self):
        # The wiki uses one-based indices. Check both the size and P(P(2)).
        op = ((((v.app(1, 4, 3, 2, 1),),),),)
        p = (v.app(1, op, 1, 1, 1, 1),)
        m = v.church(2)
        wiki = (v.app(1, p, 1),), m
        named = term(r"(\m.m (\n.n (\k\h\f\y.y k h f y) n n n n) m) (\f\x.f(f x))")
        self.assertEqual(v.parse(blc.encode(named)), wiki)
        self.assertEqual(v.cost(wiki), 82)
        self.assertEqual(v.subst(wiki[0][0], m), v.app(m, p, m))
        self.assertEqual(v.subst(v.subst(m[0], p)[0], m), (p, (p, m)))

    def test_budget(self):
        for fn in (v.launch, c.launch):
            for extra in [dict(entry=15), dict(tail=14), dict(entry=0), dict(tail=-1)]:
                with self.assertRaises(ValueError):
                    fn(**extra)
            for args in [(0, 0), (16, 0), (1, 15), (1, -1), (2, 1, 14)]:
                with self.assertRaises(ValueError):
                    fn(items=args[0], zeros=args[1], label=args[2] if len(args) > 2 else 13)
        with self.assertRaises(ValueError):
            v.trim(v.app(1, 2, 3), v.app(1, 3, 2))
        with self.assertRaises(ValueError):
            v.fan(v.app(0, 1, 2, 3), 1)
        with self.assertRaises(ValueError):
            c.Two(hs.initial(16, 3), 4).fan(3, 17)

    def test_launch(self):
        for label in range(2, 14):
            for items in range(1, 16):
                for zeros in range(16 - items):
                    p = c.launch(items, zeros, label)
                    self.assertEqual(p.counts["fan"], 4)
                    self.assertEqual(p.counts["repeat"], 1)
                    self.assertEqual(expression(p.tree), v.launch(v.BITS, items, zeros, label))

    def test_headers(self):
        for entry in range(1, 15):
            for tail in range(14):
                p = c.launch(entry=entry, tail=tail)
                self.assertEqual(expression(p.tree), v.launch(entry=entry, tail=tail))

    def test_next(self):
        for a in [k.landmark(11) * 15, c.index(entry=14, tail=13), *samples()]:
            for x in range(2, 5):
                z = h.encode(a)
                p = c.Two(hs.apply(z.raw, h.M), x)
                self.assertEqual(p.project(z).value, k.step(a, x))


if __name__ == "__main__":
    unittest.main()
