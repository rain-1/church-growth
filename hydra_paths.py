"""Directional path costs for H_{d,d-1}, all heights. See report 340.

Raw nodes and game nodes are (label, tuple(children)), as in hydra_stack.
Carry the returned paint forward. Initializing a fresh paint on each step
would not exhibit a single descending play.
"""
from collections import Counter
from dataclasses import dataclass

import hydra_reserve as hr
import hydra_stack as hs


def up(d, i):
    """Price of i upward edges, starting at the receiver."""
    return i + d*(d-2)*((i+d-1)//d)


def check_costs(d):
    """Check one period of the inequalities in the proof, with wraparound."""
    if type(d) is not int or d < 2:
        raise ValueError("depth must be at least two")
    u = [up(d, i) for i in range(2*d)]
    if not ((d-2)*d < u[1] and u[d-1] < (d-1)*d):
        raise ArithmeticError("insufficient room between the two path lengths")
    for i in range(d):
        if not (u[i] < u[i+1] and u[i+d] == u[i]+(d-1)*d):
            raise ArithmeticError("invalid period")
    return True


def inherit(h, a, parent):
    return max(0, parent-h+a) if a else 0


def replay(paint, actions):
    """Require only sibling-root raises. Replay independently in the old game."""
    for action in actions:
        op, path, value = action
        if op == "reserve":
            if path != hs.head(paint):
                raise ValueError("inactive context")
            k, changes = value
            if type(k) is not int or k < 1:
                raise ValueError("bad count")
            paint = hs.move(paint, ("raise_nest", path, (k, changes)))
        elif op in ("contract", "lower", "prune", "zero"):
            paint = hr.game_step(paint, action)
        else:
            raise ValueError("not a root-only move")
    return paint


@dataclass(frozen=True)
class Paths:
    h: int
    d: int = 3

    def __post_init__(self):
        if type(self.h) is not int or self.h < 1:
            raise ValueError("positive raw bound required")
        check_costs(self.d)

    def valid(self):
        return type(self.h) is int and self.h >= 1 and check_costs(self.d)

    @property
    def unit(self):
        return self.h+1

    @property
    def weight(self):
        return self.d**2+1

    @property
    def cap(self):
        return self.unit*self.weight*self.h

    def pos(self, path, inside=False):
        # Zero sentinel, then d-2 dummy pairs, then the actual pairs G,R.
        return ((0,)*(2*self.d-3) + tuple(i for j in path for i in (0, j))
                + ((0,) if inside else ()))

    def field(self, raw):
        """Unscaled maximum at each receiver in O(d * number of nodes)."""
        d = self.d

        def below(t, depth):
            a, cs = t
            if type(a) is not int or not 0 <= a <= self.h or (depth < d and a):
                raise ValueError("outside saturated bounds")
            children = tuple(below(c, depth+1) for c in cs)
            best = max((x[0] for x in children), default=0)
            return max(a*self.weight, best-d), children

        # For each residue i, remember the best contribution via ancestors
        # at a distance congruent to i. Non-shortest detours cannot help.
        jumps = tuple(up(d, i+1)-up(d, i) for i in range(d))

        def spread(t, outside):
            value, cs = t
            costs = (max(value, outside[0]),)+outside[1:]
            down = tuple(v-j for v, j in zip(costs, jumps))
            child = down[-1:]+down[:-1]
            return max(costs), tuple(spread(c, child) for c in cs)

        return spread(below(raw, 0), (0,)*d)

    def fit(self, raw, paint=None, *, uniform=False):
        """Build a starting assignment or check a carried assignment."""
        costs = self.field(raw)
        dummy = 2*(self.d-2)
        provided = paint is not None
        if provided:
            for expected in [0]+[self.cap]*dummy:
                if type(paint[0]) is not int or paint[0] != expected or len(paint[1]) != 1:
                    raise ValueError("bad sentinel or padding")
                paint = paint[1][0]

        def visit(t, v, s, parent):
            a, children = t
            lower = v[0]*self.unit
            due = inherit(self.h, a, parent)
            if not provided:
                inner = self.cap if uniform else lower
                outer = max(inner, due)
                forest = (None,)*len(children)
            else:
                if len(s[1]) != 1:
                    raise ValueError("expected double node")
                outer, ((inner, forest),) = s
                if (type(outer) is not int or type(inner) is not int
                        or not lower <= inner <= outer or outer < due):
                    raise ValueError(("underfunded", a, lower, due, outer, inner))
            kids = tuple(visit(c, m, sub, inner)
                         for c, m, sub in zip(children, v[1], forest, strict=True))
            return outer, ((inner, kids),)

        tree = visit(raw, costs, paint, 0)
        for _ in range(dummy):
            tree = self.cap, (tree,)
        return 0, (tree,)

    def annotated(self, raw, *, uniform=False):
        return self.fit(raw, uniform=uniform)

    def advance(self, raw, paint, n, stats=None):
        """Compile one raw move to a nonempty list of checked game moves."""
        if type(n) is not int or n < 1:
            raise ValueError("positive repetition count required")
        self.fit(raw, paint)
        stats = Counter() if stats is None else stats
        pos = self.pos
        d, c = self.d, self.d-1
        target, _ = hs.raw_step(raw, d, c, n)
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
            need = self.field(target)
            # B covers the first link even across a split at the head.
            start = len(pos(path[:-c]))
            b = min(hs.at(tree, tip[:i])[0] for i in range(start, len(tip)+1))
            parent = hs.at(tree, tip[:-1])[0]
            due = inherit(self.h, a-1, parent)
            dest = pos(path+(0,)*c, True)
            if due >= b:
                stats["split"] += 1
                distance = len(tip)-len(hs.base(tree, tip))
                emit("reserve", tip, (2, ()))
                tip = compress(tip, 1, distance)
                strip(tip)
            lower(tip, b)

            base = hs.base(tree, tip)
            w = pos(path[:-d], True)
            if len(w) < len(base):
                raise ArithmeticError("cannot reach W")
            # Only the roots of earlier siblings may need more inheritance.
            changes = tuple((w[len(base):]+(j,), b-1)
                            for j, sub in enumerate(hs.at(tree, w)[1][:-1])
                            if sub[0] < b-1)
            stats["root raises"] += len(changes)
            distance = len(w)-len(base)
            required = len(dest)-len(tip)
            extra = max(0, required-distance)
            emit("reserve", tip, (1+extra, changes))
            here = compress(tip, extra, len(tip)-len(base))
            for _ in range(max(0, distance-required)):
                strip(here, 1)
                emit("contract", here)
            while len(here) < len(dest):
                strip(here, 1)
                here += (0,)
            emit("prune", here+(len(hs.at(tree, here)[1])-1,))

            # Preserve the last c-1 pairs above W. A high contribution
            # from inside W is already covered at the matching distance.
            for j in range(c):
                q = path+(0,)*j
                value = max(b-1, hs.at(need, q)[0]*self.unit)
                if value >= b:
                    if not j:
                        raise ArithmeticError("first link must cost less than B")
                    stats["retained pair"] += 1
                lower(pos(q), max(value, due) if not j else value)
                lower(pos(q, True), value)
            lower(pos(path+(0,)*c), hs.at(tree, dest)[0])

        if not actions:
            raise ArithmeticError("empty descent")
        self.fit(target, tree)
        stats["steps"] += 1
        return target, tree, actions


if __name__ == "__main__":
    for depth in range(2, 9):
        p = Paths(9, depth)
        t = hs.initial(p.h, p.d)
        stats = Counter()
        s = p.annotated(t)
        for _ in range(32):
            t, v, moves = p.advance(t, s, 9, stats)
            if replay(s, moves) != v:
                raise ArithmeticError("root-only replay mismatch")
            s = v
        print("depth", depth, "copies", depth-1, "height", p.h, dict(stats))
