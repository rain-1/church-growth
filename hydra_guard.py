"""Height six and a reserve that survives activation. See notes 330-333.

Absolute proof phases here are (depth-3) mod 5. Each phase-4 node has a
two-node representation. The stacked variant also doubles phase 0.
The outer paint pays for activation. The inner node protects the children.
"""
from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import product
from pathlib import Path
from types import MappingProxyType

import hydra_forcing as forcing
import hydra_frames as frames
import hydra_reserve as hr
import hydra_stack as hs


TABLE = Path(__file__).parent / "results/hydra-guard6.csv"
SCALE = 8


def exception(p, a):
    return p == 4 or (p == 0 and a == 1)


def verify(ranks):
    """Check all phase-bounded histories, independently of synthesis."""
    if set(ranks) != set(hr.windows(6)):
        raise ValueError("incomplete or unexpected support")
    if any(type(x) is not int or x < 1 for x in ranks.values()):
        raise ValueError("invalid priority")
    stats = Counter()
    for (p, word), b in ranks.items():
        w, x, y, a = word
        prev = (w, x, y)
        for k, i in enumerate((a-1, a-1, w)):
            if i:
                if ranks[(p+k) % 5, prev+(i,)] >= b:
                    raise ValueError("strict comparison failed")
                stats["strict"] += 1
            prev = prev[1:]+(i,)
        for (r, history), old in ranks.items():
            d = (r-p) % 5
            if d == 3 and history[-2] == w:
                key = r, prev + history[-1:]
            elif d == 4 and history[-3] == w:
                key = r, prev[1:] + history[-2:]
            else:
                continue
            new = ranks[key]
            stats["child" if d == 3 else "grandchild"] += 1
            if d == 3 and p == 0 and a >= 2 and new >= b:
                raise ValueError('missing headroom for the second call')
            if new > old:
                if new >= b or (d == 4 and not exception(r, history[-1])):
                    raise ValueError("unauthorized increase")
                if d == 4:
                    stats["rise", r, history[-1]] += 1
    return stats


def synthesize():
    """Add strict child comparisons for phase-0 triggers of label >= 2."""
    nodes = set(hr.windows(6))
    extra = ((v, None, s) for v, w, s in hr.constraints(nodes, exception)
             if s is not None and s[0] == 0 and s[1][-1] >= 2 and v[0] == 3)
    return hr.synthesize(nodes, exception, extra=extra)


def phase(depth):
    return (depth-3) % 5


def doubled(p, stacked):
    return p == 4 or (stacked and p == 0)


def path_in(raw, q, stacked=False):
    """Path of the outer node representing a raw occurrence."""
    out = ()
    for depth, i in enumerate(q):
        if doubled(phase(depth), stacked):
            out += (0,)
        out += (i,)
        raw = raw[1][i]
    return out


def inner(raw, q, stacked=False):
    return path_in(raw, q, stacked) + ((0,) if doubled(phase(len(q)), stacked) else ())


def decorate(raw, ranks, stacked=False):
    """Least intrinsic requirements before adding inherited reserves."""
    def visit(t, word, d):
        a, f = t
        p = phase(d)
        if type(a) is not int or not 0 <= a <= 6-p or a and d < 3:
            raise ValueError("outside saturated phase bounds")
        key = p, word+(a,)
        own = SCALE*ranks[key] if a else 0
        sub = [visit(x, key[1][1:], d+1) for x in f]
        under = max((u[1] for u in sub), default=0)
        one = max(own, max((u[0] for u in sub), default=0))
        low = max(own, under)
        children = tuple(u[2] for u in sub)
        marked = (low, ((under, children),)) if doubled(p, stacked) else (low, children)
        return own, one, marked
    return visit(raw, (0, 0, 0), 0)[2]


def reserve(p, a, parent, quiet=False, stacked=False):
    if p == 4 and quiet:
        return 0
    if p == 4 and a == 1:
        return max(0, parent-2)
    if p == 0 and a:
        if stacked:
            return max(0, parent-6+a)
        return max(0, parent//SCALE*SCALE - SCALE + a)
    if p == 4 and a == 2:
        return parent
    return 0


def peak(paint):
    """The maximum intrinsic paint required anywhere in a subtree."""
    return max([paint[0]]+[peak(c) for c in paint[1]])


def trigger_floors(ranks):
    """Least phase-1 trigger ranks that could raise a child of a split 1."""
    floors = []
    for w in range(4):
        old = min(ranks[0, (i, w, 1, 1)] for i in range(5))
        prices = (price for (p, (z, x, y, a)), price in ranks.items()
                  if p == 1 and z == w and ranks[0, (a-1, w, 1, 1)] > old)
        floors.append(min(prices, default=max(ranks.values())+1))
    return tuple(floors)


def may_repeat(raw, boundary, proof):
    """The five sufficient policies of note 331 for a run starting at 0006.

    Choose ONE fixed boundary for the whole run, with quiet mode exactly
    for boundary 4. True permits any finite multiplicity at this step.
    False requires one copy to retain this particular guarantee.
    """
    if type(boundary) is not int or boundary not in range(5):
        raise ValueError("choose a phase in 0..4")
    if proof.quiet != (boundary == 4) or (boundary == 3 and not proof.eager):
        raise ValueError("incompatible proof mode for this boundary")
    path = hs.head(raw)
    if (len(path) < 2 or hs.at(raw, path)[0] or
            phase(len(path)) != boundary):
        return True
    a, f = hs.at(raw, path[:-1])
    earlier = f[:-1]
    if boundary == 4:
        return all(c[0] == 0 for c in earlier)
    if boundary == 3:
        return not a and all(map(frames.pure, earlier))
    if boundary == 0 and (a != 1 or all(c[0] != 1 for c in earlier)):
        return True
    floors = trigger_floors(proof.ranks)
    price = floors[hs.at(raw, path[:-2])[0]] if boundary == 0 else min(floors)
    # A new waiting edge at phase i leads to the residual at i-1.
    # Check every raw node from phase 2 down, excluding the deleted zero.
    low = decorate(raw, proof.ranks)

    def visit(t, q, d):
        if not d:
            return peak(hs.at(low, path_in(raw, q))) < SCALE*price
        return all(visit(c, q+(i,), d-1) for i, c in enumerate(t[1]))

    return visit((a, earlier), path[:-1], 3-boundary)


def fit(raw, low, supplied=None, *, quiet=False, stacked=False):
    """Construct an initial paint or validate a supplied one including slack."""
    def visit(t, u, s, p, parent):
        a, f = t
        value = max(u[0], reserve(p, a, parent, quiet, stacked))
        if s is not None:
            if type(s[0]) is not int or s[0] < value:
                raise ValueError(("outer paint", p, a, s[0], value))
            value = s[0]
        gate = doubled(p, stacked)
        if gate:
            if p == 4 and not quiet and a == 1 and s is not None and not s[1]:
                if value < parent-1 or peak(u) >= value:
                    raise ValueError("invalid dormant subtree")
                return value, ()
            old_outer = u[0]
            u = u[1][0]
            if s is not None:
                if len(s[1]) != 1:
                    raise ValueError("guard must have exactly one inner node")
                s = s[1][0]
                if type(s[0]) is not int or s[0] < u[0]:
                    raise ValueError(("inner paint", s[0], u[0]))
            inside = max(u[0], value) if s is None else s[0]
            if (p == 4 and inside < value and
                    (a != 1 or quiet or value < parent-1 or old_outer >= value)):
                raise ValueError(("missing cover", a, inside, value, parent))
        else:
            inside = value
        pcs = (None,)*len(f) if s is None else s[1]
        kids = tuple(visit(x, y, z, (p+1) % 5, inside)
                     for x, y, z in zip(f, u[1], pcs, strict=True))
        return (value, ((inside, kids),)) if gate else (value, kids)
    result = visit(raw, low, supplied, 2, 0)
    if result[0]:
        raise ValueError("root paint must be zero")
    return result


def rebuild(tree, pos, shape, emit, keep_last, strip, set_value, read):
    """Build the given shape at uniform paint H-1 on the active path."""
    h = hs.at(tree, pos)[0]
    v = hs.base(tree, pos)
    widths = []

    def dimensions(t, d):
        if len(widths) == d:
            widths.append(0)
        widths[d] = max(widths[d], len(t[1]))
        for c in t[1]:
            dimensions(c, d+1)
    dimensions(shape, 0)
    emit("reserve", pos, (len(widths), ()))
    q = pos
    for _ in widths:
        for _ in range(len(pos)-len(v)-1):
            keep_last(q)
            emit("contract", q)
        keep_last(q)
        q += (0,)
    # The final zero repeats its parent. At each higher level use
    # one spare copy as a zero and retain the other copies.
    for d in reversed(range(len(widths)-1)):
        k = widths[d]
        emit("zero", q, k+int(d > 0))
        if d:
            q = q[:-2]+(k,)
            strip(q)
            set_value(q, 0)

    def cut(q, u):
        t = hs.at(read(), q)
        if t[0] != h-1:
            raise ArithmeticError("wrong regenerated paint")
        for i in reversed(range(len(u[1]), len(t[1]))):
            emit("prune", q+(i,))
        for i, c in enumerate(u[1]):
            cut(q+(i,), c)
    cut(pos, shape)


class Blocked(Exception):
    """Guard collision. The raw run can continue. No divergence conclusion."""


@dataclass(frozen=True)
class Proof:
    """Compile raw moves, with explicit failure if a collision survives."""

    ranks: dict
    quiet: bool = False
    eager: bool = True
    stacked: bool = False
    carry: bool = False

    def __post_init__(self):
        if self.carry and (not self.stacked or self.quiet or self.eager):
            raise ValueError("carrying credit needs both guards and no regeneration")
        object.__setattr__(self, "ranks", MappingProxyType(dict(self.ranks)))
        verify(self.ranks)

    def annotated(self, raw):
        low = decorate(raw, self.ranks, self.stacked)
        return fit(raw, low, quiet=self.quiet, stacked=self.stacked)

    def advance(self, raw, paint, n, stats=None):
        """Supply the CURRENT head's repetition count. Reuse the output paint."""
        stacked = self.stacked
        low = decorate(raw, self.ranks, stacked)
        fit(raw, low, paint, quiet=self.quiet, stacked=stacked)
        if type(n) is not int or n < 1:
            raise ValueError("expected positive copy count")
        if self.quiet and n > 1 and not may_repeat(raw, 4, self):
            raise ValueError("unsafe phase-4 repetition in quiet mode")
        target, _ = hs.raw_step(raw, 3, 2, n)
        needed = decorate(target, self.ranks, stacked)
        p = hs.head(raw)
        a = hs.at(raw, p)[0]
        r = phase(len(p))
        if self.quiet and r == 0 and a:
            # At this step only earlier siblings of p[-3] in W matter.
            waiting = hs.at(raw, p[:-3])[1][:-1]
            if any(u[0] for _, f in waiting for u in f):
                raise ValueError("unsafe waiting family in quiet mode")
        tip = path_in(raw, p, stacked)
        b = hs.at(low, tip)[0]
        current, actions = paint, []
        stats = Counter() if stats is None else stats

        def emit(op, pos, arg=0):
            nonlocal current
            act = op, pos, arg
            current = hr.game_step(current, act)
            actions.append(act)

        def keep_last(path):
            while len(hs.at(current, path)[1]) > 1:
                emit("prune", path+(0,))

        def set_value(path, v):
            prev = hs.at(current, path)[0]
            if v > prev:
                raise ArithmeticError(("shortfall", path, prev, v))
            if v < prev:
                emit("lower", path, v)

        def strip(path):
            while hs.at(current, path)[1]:
                emit("prune", path+(0,))

        # A dormant earlier branch can become active anywhere on the
        # next spine. Expand before using its inner path.
        for depth in range(len(p)+1):
            q = p[:depth]
            if phase(depth) != 4:
                continue
            pos = path_in(raw, q, stacked)
            if hs.at(current, pos)[1]:
                continue
            stats["wake"] += 1
            shape = hs.at(low, pos)
            rebuild(current, pos, shape, emit, keep_last, strip, set_value,
                    lambda: current)
        if doubled(r, stacked):
            emit("prune", tip+(0,))
        if not b:
            set_value(tip, 0)
            if len(p) == 1:
                emit("prune", tip)
            elif doubled((r-1) % 5, stacked):
                # Repeat the inner node twice, turn the second into a
                # zero, then repeat the outer node with its retained copy.
                emit("zero", tip, 2)
                spare = tip[:-2]+(1,)
                strip(spare)
                set_value(spare, 0)
                emit("zero", spare, n)
                stats["repeat_guard"] += 1
            else:
                emit("zero", tip, n)
        else:
            if self.carry and r in (2, 4):
                # Spend all paint available through the two recent raw
                # ancestors. Include BOTH nodes of a doubled ancestor.
                start = len(path_in(raw, p[:-2], stacked))
                credit = min(hs.at(current, tip[:i])[0]
                             for i in range(start, len(tip)+1))
                if credit < b:
                    raise ArithmeticError("missing intrinsic head credit")
                if credit > b:
                    stats["spend", r] += 1
                b = credit
            budget = reserve(r, a-1, hs.at(current, tip[:-1])[0], self.quiet, stacked)
            split = budget >= b
            if split and not (r in (0, 4) and a >= 2):
                raise ArithmeticError("unexpected inherited reserve")

            def chain(k):
                # Nest k contexts at H, then contract to k copies of H-1.
                # Pruning the last context clears all old side branches.
                v = hs.base(current, tip)
                count = len(tip)-len(v)
                emit("reserve", tip, (k, ()))
                q = tip
                for _ in range(k-1):
                    for _ in range(count-1):
                        keep_last(q)
                        emit("contract", q)
                    keep_last(q)
                    q += (0,)
                strip(q)
                return q

            if split and r == 4 and not self.carry and len(hs.at(raw, p[:-3])[1]) == 1:
                # Both phase-4 paints stay high. The old W is bare.
                stats["bare"] += 1
                chain(5 if stacked else 4)
                fit(target, needed, current, quiet=self.quiet, stacked=stacked)
                return target, current, actions
            if split and r == 4 and self.eager:
                # The deeper prices of the copied branch can be small
                # even if the context used to reach them is expensive.
                shape = hs.at(needed, tip)
                if peak(shape) < hs.at(current, tip)[0]:
                    stats["preempt"] += 1
                    rebuild(current, tip, shape, emit, keep_last, strip,
                            set_value, lambda: current)
                    fit(target, needed, current, quiet=self.quiet, stacked=stacked)
                    return target, current, actions
            # Slide the inexpensive node down to the inside of L2
            # whenever its two-level debt fits, regardless of deeper prices.
            deep = (stacked and split and r == 4 and
                    hs.at(needed, inner(target, p+(0,), stacked))[0] < b)
            if deep:
                tip = chain(4)
                set_value(tip, b)
                stats["slide"] += 1
            elif split:
                tip = chain(2)
                set_value(tip, b)
                stats["split", r] += 1
            else:
                set_value(tip, b)

            # Use the old inner node of W as the anchor. All intervening
            # nodes are protected by the three-layer minimum.
            v = hs.base(current, tip)
            w = inner(raw, p[:-3], stacked)
            if len(w) < len(v):
                raise ArithmeticError("missing access to third ancestor")
            gap = len(w)-len(v)
            changes, sleep = [], []
            dest = inner(target, p+(0, 0), stacked)

            def bring_up(node, q):
                if node[0] < b-1:
                    changes.append((q, b-1))
                for i, sub in enumerate(node[1]):
                    bring_up(sub, q+(i,))

            for j, sibling in enumerate(hs.at(current, w)[1][:-1]):
                q = w[len(v):]+(j,)
                if sibling[0] < b:
                    bring_up(sibling, q)
                    continue
                if r == 1 and hs.at(raw, p[:-3]+(j,))[0] == 1 and sibling[1]:
                    # A high guard, with no permission to raise anything.
                    inside, kids = sibling[1][0]
                    stats["checked_guard"] += 1
                    for k, child in enumerate(kids):
                        if hs.at(raw, p[:-3]+(j, k))[0] != 1:
                            continue
                        # R only covers two raw levels. A large price
                        # three levels down belongs to the child's own
                        # minimum and is unchanged by the copy.
                        label = hs.at(raw, p[:-3])[0]
                        want = SCALE*self.ranks[0, (a-1, label, 1, 1)]
                        if want > min(inside, child[0]):
                            high = peak(hs.at(needed, dest+(j,)))
                            if self.carry or high >= sibling[0]:
                                raise Blocked(b, sibling[0], inside, child[0], want, high)
                            sleep.append(dest+(j, 0))
                            stats["sleep"] += 1
                            break
            # Keep the suffix ending at the old inner W, filling any
            # shortage of edges with contracted contexts (note 330).
            extra = max(0, len(dest)-len(tip)-gap)
            emit("subtree", tip, (1+extra, tuple(changes)))
            here = tip
            for _ in range(extra):
                for _ in range(len(tip)-len(v)-1):
                    keep_last(here)
                    emit("contract", here)
                keep_last(here)
                here += (0,)
            for _ in range(max(0, gap-(len(dest)-len(tip)))):
                keep_last(here)
                emit("contract", here)
            while len(here)<len(dest):
                keep_last(here)
                here += (0,)
            emit("prune", here+(len(hs.at(current, here)[1])-1,))
            for branch in sleep:
                emit("prune", branch)
            # New chain nodes, and possibly a guard over the root of W.
            # Keep the inner W itself at its constructor-supplied paint.
            for path0 in (p, p+(0,), p+(0, 0)):
                pos = path_in(target, path0, stacked)
                ipos = inner(target, path0, stacked)
                if pos == dest:
                    break
                j = phase(len(path0))
                x = hs.at(target, path0)[0]
                parent = hs.at(current, pos[:-1])[0]
                val = max(hs.at(needed, pos)[0], reserve(j, x, parent, self.quiet, stacked))
                if self.carry and r in (0, 2) and len(path0) <= len(p)+1:
                    # Keep the unspent part of the call for its successors.
                    val = max(val, b-1)
                if split and r == 4 and path0 == p:
                    val = parent-1
                set_value(pos, val)
                if pos != ipos and ipos != dest:
                    # A split puts the small inner node under L1, or
                    # under L2 when we could slide it down one level.
                    low_inside = split and path0 == (p+(0,) if deep else p)
                    set_value(ipos, b-1 if low_inside else val)
        fit(target, needed, current, quiet=self.quiet, stacked=stacked)
        return target, current, actions


@cache
def checked(quiet=False):
    return Proof(hr.load(TABLE), quiet)


def certify_six(indices):
    """Certificate for the initial 0006 path with fixed phase indices.

    The structural proof of note 331 uses a unit index at any one phase.
    None is inconclusive for that historical method. For the unrestricted
    proof use hydra_six.certificate().
    """
    frames.check_indices(indices)
    if 1 in indices:
        return checked(quiet=indices[4] == 1)
    return None


def crossings():
    """The terminating half of the five-boundary theorem in note 331.

    Retain two copies at each repetition. These are selected observations,
    not a prefix of successive moves. Rejection survives extra siblings.
    """
    script = "36 45 54 63 72 94 110 100 90 80 70"
    seen = []
    for event in forcing.replay(hs.initial(6, 3), script, copies=2):
        d = len(event.path)
        i = phase(d)
        if not may_repeat(event.before, i, checked(i == 4)):
            seen.append((d, i))
    if seen != [(11, 3), (10, 2), (9, 1), (8, 0), (7, 4)]:
        raise ArithmeticError("failed to cross every boundary")
    return seen


def example():
    """Eleven nodes, three non-unit repetitions, one dormant branch."""
    t = hs.apply(hs.leaf(3), hs.leaf(0))
    t = 0, (t, hs.leaf(2))
    t = 0, (hs.leaf(0), (0, (t,)))
    for _ in range(4):
        t = hs.apply(t, hs.leaf(0))
    return t


def demo(eager=False):
    """Replay the finite example in note 331, including its wake-up."""
    proof = checked() if eager else Proof(checked().ranks, eager=False)
    t = example()
    s = proof.annotated(t)
    stats = Counter()
    copies = {3: 2, 7: 3, 16: 2}
    for i in range(1, 543):
        u, v, actions = proof.advance(t, s, copies.get(i, 1), stats)
        if not actions or hr.replay(s, actions) != v:
            raise ArithmeticError("invalid descent")
        t, s = u, v
        stats["steps"] += 1
        stats["moves"] += len(actions)
    if t != hs.leaf(0):
        raise ArithmeticError("example did not finish")
    return stats


def main():
    ranks = hr.load(TABLE)
    print("height 6:", len(ranks), "positive windows, largest rank", max(ranks.values()))
    print(dict(verify(ranks)))
    print("trigger floors by parent label", trigger_floors(ranks))
    if synthesize() != ranks:
        raise ArithmeticError("could not reconstruct the table")
    masks = list(product((1, 2), repeat=5))
    unknown = [m for m in masks if certify_six(m) is None]
    print("note 331 alone proves", len(masks)-len(unknown), "of", len(masks))
    print("outside note 331 (2 means repetition allowed)", unknown)
    print("For all supports including D at six, run python3 hydra_six.py")
    print("forced on termination (depth, boundary)", crossings())
    print("regeneration example (deferred)", dict(demo()))
    print("regeneration example (eager)", dict(demo(True)))


if __name__ == "__main__":
    main()
