"""Ancestry and inherited reserves for the height-six hydra. Notes 332-333."""
from collections import Counter
from functools import cache, cached_property
from itertools import chain, product
from pathlib import Path

import hydra_frames as frames
import hydra_guard as g
import hydra_reserve as hr
import hydra_stack as hs


TABLE = Path(__file__).parent / "results/hydra-six.csv"
S = g.SCALE


def ceiling(v, u, w):
    """Bound a later phase-1 trigger beside a new phase-4 gap."""
    if v == 5:
        return 5
    if not v and u == w:
        return w+1
    return 4


def synthesize():
    """Solve the old comparisons together with 494 future charges."""
    nodes = set(hr.windows(6))
    strict = ((v, None, s) for v, _, s in hr.constraints(nodes, g.exception)
              if s is not None and s[0] == 0 and s[1][-1] >= 2 and v[0] == 3)
    future = (((0, (i, w, 1, 1)), None, (4, (v, u, w, 2)))
              for v, u, w in product(range(6), range(5), range(4))
              for i in range(ceiling(v, u, w)))
    return hr.synthesize(nodes, g.exception, extra=chain(strict, future))


def verify(ranks):
    """Check all ordinary rows and all the inequalities in the ancestry proof."""
    counts = g.verify(ranks)
    if S != 8:
        raise ValueError("unexpected price scale")
    for (p, word), b in ranks.items():
        v, u, w, a = word
        if p != 4 or a != 2:
            continue
        for i in range(5):
            if (i < v or i <= w or (i < 4 and (u != w or v != 0))):
                if ranks[0, (i, w, 1, 1)] >= b:
                    raise ValueError("future charge")
                counts["future"] += 1
    low = [0]+[ranks[2, (1, 1, 0, f)] for f in range(1, 5)]
    if not all(x < y for x, y in zip(low, low[1:])):
        raise ValueError("phase-2 costs out of order")
    for f in range(1, 5):
        for j in range(4):
            if S*ranks[0, (f, j, 2, 1)]-1 < S*low[f]+1+f:
                raise ValueError("initial inherited credit")
            counts["endowment"] += 1
    for w in range(3):
        if low[w] >= ranks[4, (0, w, w, 2)]:
            raise ValueError("small sibling costs too much")
        counts["small"] += 1
        for y in range(w+3, 6):
            if ranks[0, (w, w, 2, y)] <= max(low):
                raise ValueError("large older label insufficient")
            counts["large"] += 1
    return counts


class Six(g.Proof):
    """The carrying version, with all source-specific checks enabled."""

    def __init__(self, ranks):
        super().__init__(ranks, stacked=True, carry=True, eager=False)
        if not self.valid():
            raise ValueError("incomplete ancestry checks")

    @cached_property
    def _checked(self):
        # The base class has frozen a private copy of the input table.
        checks = verify(self.ranks)
        return (checks["future"], checks["endowment"], checks["small"],
                checks["large"]) == (494, 16, 3, 6)

    def valid(self):
        return self._checked

    def annotated(self, raw):
        paint = super().annotated(raw)
        audit(raw, paint, self)
        return paint

    def advance(self, raw, paint, n, stats=None):
        audit(raw, paint, self)
        target, result, actions = super().advance(raw, paint, n, stats)
        if not actions:
            raise ArithmeticError("empty descent")
        audit(target, result, self, stats)
        return target, result, actions


@cache
def certificate():
    return Six(hr.load(TABLE))


def charge(ranks, f):
    return S*ranks[2, (1, 1, 0, f)] if f else 0


def audit(t, paint, proof, stats=None):
    """Check the inductive hypotheses on a particular decorated tree.

    Reconstruct a sufficient ceiling from the available paint. No provenance
    tags or simulator-internal counters are required.
    """
    if not isinstance(proof, Six):
        raise ValueError("expected the two-level carrying algorithm")
    r = proof.ranks
    low = g.decorate(t, r, True)
    g.fit(t, low, paint, stacked=True)
    stats = Counter() if stats is None else stats

    def visit(node, s, path, ancestors):
        a, children = node
        p = g.phase(len(path))
        if a == 6 and not all(map(frames.pure, children)):
            raise ValueError("positive descendant of a 6")
        if p == 4 and a == 2 and any(c[0] == 6 for c in children):
            raise ValueError("a 2 cannot have a 6 here")
        if (p != 4 or a == 2) and any(
                x[0] < y[0] for x, y in zip(children, children[1:])):
            raise ValueError(("sibling order", path))
        inner = s
        if p in (0, 4):
            if not s[1]:
                raise ValueError("unexpected dormant branch")
            inner = s[1][0]

        if p == 1 and not a and children:
            # Consecutive phases q,z,v = 4,0,1. A phase-1 zero
            # with a positive child cannot be under a large z.
            f = children[0][0]
            z, zs = ancestors[-1]
            if f and z[0] >= 2:
                raise ValueError(("numerical parent", path))
            if f and len(ancestors) >= 2:
                q = ancestors[-2][0]
                if q[0] == 2 and path[-2] and q[1][0][0] >= 3:
                    stats["fund"] += 1
                    debt = charge(r, f)+1
                    if z[0] or min(zs[0], zs[1][0][0], s[0]) < debt+f:
                        raise ValueError(("fund", path, f))
                    for child, paid in zip(children, inner[1], strict=True):
                        if paid[0] < debt+child[0]:
                            raise ValueError(("successor", path, child[0]))

        if p == 2 and a < 3 and children and ancestors:
            v = ancestors[-1][0]
            if not v[0] and v[1][0][0] > a:
                # The equal pair u=w came with an expensive older argument.
                flagged = any(w == a and any(x == 2 and any(y >= a+3 for y, _ in xs)
                                             for x, xs in ws)
                              for w, ws in children)
                if flagged:
                    stats["retained"] += 1
                    if s[0] <= charge(r, v[1][0][0]):
                        raise ValueError(("lost credit", path))

        if p == 4 and s[0] > inner[0]:
            stats["gap"] += 1
            if len(ancestors) < 3:
                raise ValueError("split in numerical prefix")
            w = ancestors[-1][0]
            u = ancestors[-2][0]
            v = ancestors[-3][0]
            k = next((i for i in sorted({5, 4, w[0]+1}, reverse=True)
                      if all(S*r[0, (l, w[0], 1, 1)] <= inner[0]-5
                             for l in range(i))), None)
            if k is None or v[0] > k:
                raise ValueError(("missing ceiling", path, v[0], k))
            stats["ceiling", k] += 1
            for x, xs in w[1][path[-1]:]:
                if x > 1 or any(y > 1 or any(b > k for b, _ in ys)
                                for y, ys in xs):
                    raise ValueError(("right family", path, k))
            if k < 5:
                if w[0] and len(ancestors) >= 4 and ancestors[-4][0][0] > k+1:
                    raise ValueError(("external label", path, k))
                for _, ws in u[1][path[-2]:]:
                    if any(y > k+1 for _, xs in ws for y, _ in xs):
                        raise ValueError(("older charge", path, k))

        for i, (child, sub) in enumerate(zip(children, inner[1], strict=True)):
            visit(child, sub, path+(i,), ancestors+((node, s),))

    visit(t, paint, (), ())
    return stats


def certify_six(indices):
    """Uniform in all five positive indices. They impose no further test."""
    frames.check_indices(indices)
    proof = certificate()
    proof.annotated(hs.initial(6, 3))
    return proof


def handoff(f):
    """A small test of the two inherited bounds. See note 332.

    The two explicit prunings save a long wait. This is a test of the
    induction, not a claim about a configuration reached by D.
    """
    if type(f) is not int or not 1 <= f <= 3:
        raise ValueError("use a starting label from 1 to 3")
    proof = certificate()
    t = 2, tuple(hs.leaf(i) for i in (5, 1, 1))
    t = 0, (t,)
    t = f, (hs.leaf(0), t)
    t = 2, (t,)
    for _ in range(4):
        t = hs.apply(t, hs.leaf(0))
    paint = proof.annotated(t)
    stats = Counter()
    for i, n in enumerate((1, 2, 1, 1, 2, 1), 1):
        if i in (5, 6):
            depth = 18-i
            q = hs.head(t)[:depth]
            pos = g.inner(t, q, True)
            a, children = hs.at(t, q)
            paint = hr.replay(paint, [("prune", pos+(j,), 0)
                                      for j in reversed(range(len(children)))])
            t = hs.splice(t, q, (hs.leaf(a),))
        path = hs.head(t)
        if i == 6:
            u = hs.at(paint, g.inner(t, path[:-2], True))[0]
        t, result, moves = proof.advance(t, paint, n, stats)
        if hr.replay(paint, moves) != result:
            raise ArithmeticError("bad handoff replay")
        paint = result
    if not stats["fund"] or not stats["retained"] or stats["slide"] != 1:
        raise ArithmeticError("did not exercise the inherited reserve")
    return u, charge(proof.ranks, f)


def main():
    ranks = hr.load(TABLE)
    print("height 6:", len(ranks), "positive windows, largest rank", max(ranks.values()))
    print(dict(verify(ranks)))
    if synthesize() != ranks:
        raise ArithmeticError("could not reconstruct the table")
    for indices in product((1, 2), repeat=5):
        certify_six(indices)
    print("32/32 supports, including D at six")
    print("retained paint and required price", [handoff(f) for f in (1, 2, 3)])
    print("First positive input outside this proof: 7")


if __name__ == "__main__":
    main()
