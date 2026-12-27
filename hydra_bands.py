"""Uniform three-generation credit. See notes 338–339.

Here h bounds raw labels everywhere, independent of phase. At h=8
the largest label is required to be under zero, with only zero descendants.
"""
from collections import Counter
from dataclasses import dataclass
from functools import cache, cached_property
from itertools import product

import hydra_frames as frames
import hydra_reserve as hr
import hydra_stack as hs


def pos(path, inside=False):
    """All raw nodes are doubled."""
    return tuple(i for j in path for i in (0, j)) + ((0,) if inside else ())


def inherited(h, a, parent):
    return max(0, parent-h+a) if a else 0


def pure_forest(children):
    return all(not a and pure_forest(kids) for a, kids in children)


def freight(t):
    """Largest label three edges down with penultimate label >= 2."""
    return max((y for _, ws in t[1] for x, xs in ws if x >= 2 for y, _ in xs), default=0)


def at_depth(forest, d):
    if not d:
        return max((a for a, _ in forest), default=0)
    return max((at_depth(cs, d-1) for _, cs in forest), default=0)


def check_gap(path, t, ancestors, account, k, stats):
    """An attached gap can use its grandparent. A moved one has extra bounds."""
    d = len(path)
    x = t[0]
    if d < 3 or not 1 <= x < k:
        raise ValueError(("gap", path, k))
    v, u, w = ancestors[-3:]
    if max(v[0], at_depth(v[1], 0), at_depth(u[1], 0), at_depth(u[1], 1)) > k:
        raise ValueError(("branch", path, k))
    right = w[1][path[-1]:]
    if (max(at_depth(right, 0), at_depth(right, 1)) > x
            or max(at_depth(right, 2), at_depth(right, 3)) > k):
        raise ValueError(("right family", path, k))
    if at_depth(u[1][path[-2]:], 2) > k+1:
        raise ValueError(("waiting family", path, k))
    if account:
        stats["attached"] += 1
        return
    if d < 8:
        raise ValueError(("missing copied prefix", path))
    b, s, r, q, z = ancestors[-8:-3]
    for j, node in enumerate((z, q, r, s, b), 1):
        if node[0] > k+j:
            raise ValueError(("external", path, j, k))
    for j in range(2, 6):
        if at_depth(ancestors[-j-1][1][path[-j-1]:], 2) > k+j:
            raise ValueError(("cone", path, j, k))
    stats["moved"] += 1


@dataclass(frozen=True)
class Bands:
    h: int

    def __post_init__(self):
        if type(self.h) is not int or self.h < 1:
            raise ValueError("positive raw bound required")

    @property
    def unit(self):
        return self.h+1

    @property
    def band(self):
        return 10*self.unit**2

    def price(self, word):
        if not word[-1]:
            return 0
        m = max(word)
        j = max(key for a, key in zip(word, (1, 2, 3, 0)) if a == m)
        return self.band*m+(j+1)*self.unit**2+word[-1]*self.unit

    @cached_property
    def ranks(self):
        """One phase-independent row per positive word, for the small frontier."""
        return {word: self.price(word) for word in product(range(self.h+1), repeat=4) if word[-1]}

    def valid(self):
        """True only in the proved range. A larger run is an experiment."""
        return self.h <= 8

    def minima(self, raw):
        """Only intrinsic prices in the two-level maxima."""
        def visit(t, word, d):
            a, children = t
            if type(a) is not int or not 0 <= a <= self.h or (a and d < 3):
                raise ValueError("outside saturated bounds")
            own = self.price(word+(a,))
            sub = [visit(c, word[1:]+(a,), d+1) for c in children]
            one = max([own]+[x[0] for x in sub])
            under = max((x[1] for x in sub), default=0)
            return own, one, (max(own, under), ((under, tuple(x[2] for x in sub)),))
        return visit(raw, (0, 0, 0), 0)[2]

    def fit(self, raw, paint=None, stats=None, *, uniform=False):
        """Construct minimum initial paint or validate every invariant."""
        low = self.minima(raw)
        stats = Counter() if stats is None else stats
        floor = (self.h+1)*self.band if uniform else 0

        def visit(t, m, s, q, tpath, amounts, maxima):
            a, children = t
            if self.h == 8 and a == 8 and (tpath[-1][0] or not pure_forest(children)):
                raise ValueError(("eight must be isolated", q))
            oldest = 0
            for c in reversed(children):
                if c[0] < oldest and c != hs.leaf(0):
                    raise ValueError(("sibling order", q))
                oldest = max(oldest, c[0])
            minimum = max(m[1][0][0], self.band*freight(t))
            for i, senior in enumerate(maxima[:2]):
                if senior:
                    minimum = max(minimum, self.band*senior+(2-i)*self.unit+1+a)
            need = max(minimum, m[0], inherited(self.h, a, amounts[-1] if q else 0))
            if maxima[2]:
                need = max(need, self.band*maxima[2]+1+a)
            if s is None:
                outer = inner = max(need, floor if q else 0)
                forest = (None,)*len(children)
            else:
                if len(s[1]) != 1:
                    raise ValueError("expected double node")
                outer = s[0]
                inner, forest = s[1][0]
                if (type(outer) is not int or type(inner) is not int or
                        not minimum <= inner <= outer or outer < need or (not q and outer)):
                    raise ValueError(("minimum", q, outer, inner, need, minimum))
                if outer > inner:
                    k = min(self.h, (inner+1)//self.band)
                    check_gap(q, t, tpath, len(q) >= 2 and amounts[-2] <= inner+1, k, stats)
                    stats["ceiling", k] += 1
            next_max = (oldest,)+maxima[:2]
            kids = tuple(visit(c, cm, cs, q+(j,), tpath+(t,), amounts+(inner,), next_max)
                         for j, (c, cm, cs) in enumerate(zip(children, m[1][0][1], forest, strict=True)))
            return outer, ((inner, kids),)

        return visit(raw, low, paint, (), (), (), (0, 0, 0))

    def annotated(self, raw, *, uniform=False):
        return self.fit(raw, uniform=uniform)

    def advance(self, raw, paint, n, stats=None):
        """Retain the returned paint between calls. Counts may vary per move."""
        if type(n) is not int or n < 1:
            raise ValueError("positive repetition count required")
        self.fit(raw, paint)
        stats = Counter() if stats is None else stats
        target, _ = hs.raw_step(raw, 3, 2, n)
        path = hs.head(raw)
        a = hs.at(raw, path)[0]
        tip = pos(path)
        tree, actions = paint, []

        def emit(op, q, k=0):
            nonlocal tree
            act = op, q, k
            tree = hr.game_step(tree, act)
            actions.append(act)

        def strip(q, leave=0):
            while len(hs.at(tree, q)[1]) > leave:
                emit("prune", q+(0,))

        def lower(q, value):
            if hs.at(tree, q)[0] < value:
                raise ArithmeticError(("shortfall", q, value))
            if hs.at(tree, q)[0] > value:
                emit("lower", q, value)

        def compress(q, count, distance):
            # Contract complete contexts to single edges, keeping the last.
            for _ in range(count):
                for _ in range(distance-1):
                    strip(q, 1)
                    emit("contract", q)
                strip(q, 1)
                q += (0,)
            return q

        emit("prune", tip+(0,))
        if not a:
            lower(tip, 0)
            if len(path) == 1:
                emit("prune", tip)
            else:
                emit("zero", tip, 2)
                spare = tip[:-2]+(1,)
                strip(spare)
                lower(spare, 0)
                emit("zero", spare, n)
        else:
            need = self.minima(target)
            start = len(pos(path[:-2]))
            b = min(hs.at(tree, tip[:i])[0] for i in range(start, len(tip)+1))
            parent = hs.at(tree, tip[:-1])[0]
            due = inherited(self.h, a-1, parent)
            split = due >= b
            dest = pos(path+(0, 0), True)
            if split:
                stats["split"] += 1
                distance = len(tip)-len(hs.base(tree, tip))
                emit("reserve", tip, (2, ()))
                tip = compress(tip, 1, distance)
                strip(tip)
            lower(tip, b)

            # Use the old inner W as anchor. Raise only eligible branches.
            base = hs.base(tree, tip)
            w = pos(path[:-3], True)
            if len(w) < len(base):
                raise ArithmeticError("cannot reach W")
            changes = []

            def raise_below(t, q):
                if t[0] < b-1:
                    changes.append((q, b-1))
                for i, sub in enumerate(t[1]):
                    raise_below(sub, q+(i,))

            for j, sub in enumerate(hs.at(tree, w)[1][:-1]):
                if sub[0] < b:
                    raise_below(sub, w[len(base):]+(j,))
                elif sub[0] > sub[1][0][0]:
                    stats["read gap"] += 1

            distance = len(w)-len(base)
            required = len(dest)-len(tip)
            extra = max(0, required-distance)
            emit("subtree", tip, (1+extra, tuple(changes)))
            here = compress(tip, extra, len(tip)-len(base))
            for _ in range(max(0, distance-required)):
                strip(here, 1)
                emit("contract", here)
            while len(here) < len(dest):
                strip(here, 1)
                here += (0,)
            emit("prune", here+(len(hs.at(tree, here)[1])-1,))

            for j in (0, 1):
                q = path+(0,)*j
                outer, inner = pos(q), pos(q, True)
                due = inherited(self.h, a-1, hs.at(tree, outer[:-1])[0])
                value = max(b-1, due, hs.at(need, outer)[0],
                            self.band*freight(hs.at(target, q)))
                lower(outer, value)
                lower(inner, b-1 if split and not j else value)
            lower(pos(path+(0, 0)), hs.at(tree, dest)[0])

        if not actions:
            raise ArithmeticError("empty descent")
        self.fit(target, tree, stats)
        return target, tree, actions


@cache
def certificate():
    return Bands(8)


def certify_eight(indices):
    frames.check_indices(indices)
    proof = certificate()
    proof.annotated(hs.initial(8, 3))
    return proof


def transfer(top=7, h=8):
    """Exercise all five return bounds. A larger run may fail the induction."""
    proof = Bands(h)
    high = 2, (hs.leaf(top),)
    t = 0, ((2, (high, high)), hs.leaf(2))
    for _ in range(6):
        t = hs.apply(t, hs.leaf(0))
    paint = proof.annotated(t)
    stats = Counter()
    for d, n in [(7, 1), (9, 2), (8, 1), (8, 2), (7, 1),
                 (7, 2), (7, 1), (7, 1), (8, 1)]:
        q = hs.head(t)[:d]
        if len(q) != d:
            raise ArithmeticError("lost handoff path")
        a, children = hs.at(t, q)
        paint = hr.replay(paint, [("prune", pos(q, True)+(i,), 0)
                                  for i in reversed(range(len(children)))])
        t = hs.splice(t, q, (hs.leaf(a),))
        t, after, moves = proof.advance(t, paint, n, stats)
        if hr.replay(paint, moves) != after:
            raise ArithmeticError("could not replay transfer")
        paint = after
    return stats


if __name__ == "__main__":
    for m in product((1, 2), repeat=5):
        certify_eight(m)
    print("height eight, 32/32 supports under the uniform reserve theorem")
    print("low gap transferred past the expensive branch", dict(transfer()))
    print("First positive input outside this proof: 9")
