"""Finite witnesses for the family arguments in reports 362–365."""
from collections import Counter
import random
import unittest

import blc
import buchholz as b
from hydra_family import profile, atlas
from hydra_paths import Paths
import hydra_stack as hs
import upper61 as u


def labelled_forests(size):
    if not size:
        yield ()
        return
    for width in range(1, size+1):
        for children in labelled_forests(width-1):
            for rest in labelled_forests(size-width):
                for i in (0, u.H-1, u.H):
                    yield ((i, children),) + rest


def occupied():
    """Exhaust trees with three paints, including the auxiliary index H."""
    totals = Counter()
    for size in range(1, 6):
        for children in labelled_forests(size-1):
            t = (0, children)
            a = (u.rank(t),)
            u.require(b.ot(a) and b.diagonal(1) <= a < b.diagonal(u.H+1))
            totals["trees"] += 1
            path, label = u.unpack(t)
            if len(path) < (1 if label else 2):
                continue
            for k in (0, 1, 2, 6):
                out = u.copy(path, label-1, k) if label else u.repeat(path, k)
                u.descend(t, out)
                u.require(u.mass(out) <= (k+1)*size)
                totals["copies" if label else "repeats"] += 1
    return totals


def downward(tree, d):
    a, forest = tree
    return max(a*(d*d+1), max((downward(t, d)-d for t in forest), default=0))


def survives(old, new):
    """The new forest may be missing the last active child in a copy."""
    u.require(new[0] <= old[0] and len(new[1]) <= len(old[1]))
    for a, b1 in zip(old[1], new[1]):
        survives(a, b1)


def field_check(rng, d, h):
    """Use a real positive raw step. Verify the field and the split into chains."""
    c = d-1
    height = rng.randint(d, 3*d)
    i = rng.randrange(h)
    tree = hs.leaf(i+1)

    def side(level, depth):
        a = rng.randint(0, h) if level >= d else 0
        return a, tuple(side(level+1, depth-1) for _ in range(rng.randrange(3))) if depth else ()

    for level in reversed(range(height)):
        a, wait = side(level, 2)
        tree = a, wait+(tree,)
    field = Paths(h, d).field
    old = field(tree)
    new = field(hs.raw_step(tree, d, c, 2)[0])
    path = hs.head(tree)
    for k in range(height):
        src = hs.at(old, path[:k])
        dst = hs.at(new, path[:k])
        survives((src[0], src[1][:-1]), (dst[0], dst[1][:-1]))
    start = height-d
    w = hs.at(tree, path[:start])
    W = hs.at(old, path[:start])
    survives(W, hs.at(new, path+(0,)*c))
    j = min(hs.at(old, path[:k])[0] for k in range(start+1, height))-1
    f = downward((w[0], w[1][:-1]), d)
    q = [max(j, f-d*r) for r in range(c+1)]
    u.require(0 <= j == q[c])
    for r in range(1, c+1):
        u.require(hs.at(new, path+(0,)*(c-r))[0] <= q[r])

    # The physical spine, indexed by the corresponding raw depth.
    top = (d*d+1)*h
    chains = {z: [top]*h for z in range(2-d, 0)}
    for z in range(height+1):
        label = hs.at(tree, path[:z])[0]
        own = hs.at(old, path[:z])[0]
        parent = hs.at(old, path[:z-1])[0] if z else 0
        chains[z] = [max(own, parent if k < label else 0)
                     for k in range(h+rng.randrange(3))]
    prefix = chains[height][:i]
    u.require(chains[height][i] > j)
    flat = [0]
    index = {}
    for z in range(2-d, height):
        index[z] = len(flat)
        flat.extend(chains[z])
    flat.extend(prefix)
    anchor = max(k for k, paint in enumerate(flat) if paint <= j)
    block = [j]+flat[anchor+1:]
    # Keep every position up to W's innermost node in the final block.
    end = index[start+1]-anchor
    u.require(1 <= end <= len(block))
    before = len(block)*((c+1)*h-1)
    kept = block*((c+1)*h-1)+block[:end]
    # The first c blocks of h copies each suffice when no suffix is expensive.
    cuts = [h*r*len(block) for r in range(c+1)]
    if W[0] > j:
        cuts[c] = before+index[start]-anchor
    for r in range(1, c):
        if q[r] > j:
            u.require(anchor < index[start-r])
            cuts[c-r] = before+index[start-r]-anchor
    cuts.append(len(kept))
    for k in range(c+1):
        chain = kept[cuts[k]:cuts[k+1]]
        u.require(len(chain) >= h)
        if k == c:
            u.require(min(chain) >= max(W[0], q[1]))
        else:
            u.require(min(chain) >= q[c-k])
    u.require(all(v >= hs.at(old, path[:-1])[0] for v in prefix))
    return max((r for r in range(1, c) if q[r] > j), default=0)


class Family(unittest.TestCase):
    def test_patcail_wrappers(self):
        # The wiki uses one-based indices. Here index 0 denotes the input.
        from atlas import numeral
        from hydra_programs import program, operator
        p = program(3, 3)
        two, three = numeral(2), numeral(3)

        def launch(clock, seed):
            body = clock, operator(3, 3)
            for _ in range(4):
                body = body, 0
            return (body,), seed

        def iterate(clock):
            body = (clock, p), 0
            return (body,), two

        for size, source in (
            (90, launch((0, 0), two)),
            (94, launch(((0, 0), 0), two)),
            (95, launch((0, 0), three)),
            (96, iterate(0)),
            (100, iterate((0, 0))),
        ):
            code = blc.encode(source)
            self.assertEqual(len(code), size)
            self.assertEqual(blc.parse(code), source)

    def test_sizes_and_rays(self):
        rows = atlas(200)
        self.assertEqual(len({r["blc"] for r in rows}), len(rows))
        self.assertEqual([profile(*x)["bits"] for x in
                          [(2, 2), (3, 2), (3, 3), (3, 4), (4, 2)]],
                         [47, 61, 68, 75, 76])
        self.assertEqual(profile(4, 2)["positive"], "open")
        self.assertEqual(profile(4, 4)["lower"], "E(n-4)")
        self.assertEqual(profile(6, 4)["lower_scope"], "on success")
        self.assertEqual(profile(6, 4)["smaller_pair"], "3/2")
        self.assertEqual(profile(6, 3)["smaller_pair"], "4/2")

    def test_occupied(self):
        totals = occupied()
        self.assertEqual(totals, {"trees": 1291, "copies": 3440, "repeats": 1092})

    def test_first_rank(self):
        for d in range(2, 7):
            for c in range(d, d+4):
                for h in (1, 2, u.H+1):
                    t, saved = hs.raw_step(hs.initial(h, d), d, c, 2)
                    self.assertFalse(saved)
                    a = (u.rank(hs.paint(t, d)),)
                    self.assertTrue(b.ot(a))
                    for _ in range(2*(d+c+1)):
                        self.assertEqual(len(a), 1)
                        a = a[0][1]
                    self.assertEqual(a, ())

    def test_suffix(self):
        rng = random.Random(364)
        for d in range(3, 9):
            counts = Counter(field_check(rng, d, rng.randint(1, 7)) for _ in range(500))
            self.assertIn(0, counts)
            self.assertIn(d-2, counts)


if __name__ == "__main__":
    unittest.main()
