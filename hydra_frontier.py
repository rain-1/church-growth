"""Frontier certificates and comparisons for H_{3,2}. Notes 319–321, 327 and 332–341."""
import argparse
from collections import Counter
import csv
from pathlib import Path
from functools import cache
from math import comb, inf

import blc
import hydra_phase as hp
import hydra_programs as src
import hydra_stack as hs
import hydra_reserve as hr
import hydra_six
import hydra_seven
import hydra_bands
import hydra_paths


MAX_HEIGHT = inf
ARCHIVE_HEIGHT = 8


def frontier():
    op = src.operator(3, 2)
    for m in (5, 6):
        for body in src.trees(m, op):
            term = body,
            p = src.recognize(term)
            # Preserve the six original examples after their classification.
            if p.state[0] == 4 and p.state[2] and (m == 5 or p.strict):
                yield term


def initial_forest(term):
    """Leaf counts of the input-only trees in the first L run, from H up."""
    def walk(t):
        if t == 0:
            return 1, None
        if len(t) == 1:  # H
            return 0, ((), True)
        i, left = walk(t[0])
        j, right = walk(t[1])
        if left is not None:
            return 0, (left[0], False)
        if right is not None:
            parts, active = right
            return 0, (parts+(i,) if active else parts, active)
        return i+j, None

    return walk(term[0])[1][0]


def first_run(term):
    """Initial L leaf count along the marked path of a recognized program."""
    return sum(initial_forest(term))


def starts(height):
    # Before saturation each input-only sibling can be collapsed to a single
    # positive numeral. L steps at X_height append zero children to it.
    yield from hp.windows(hs.initial(height, 3))
    yield 4, (0, 0, height, 0)
    for r in range(5):
        yield r, (0, 0, 0, 0)


@cache
def certificate(height):
    """Original proofs through eight, then the all-height path proof."""
    if type(height) is not int or height < 1:
        raise ValueError("positive integer height required")
    if height > ARCHIVE_HEIGHT:
        return hydra_paths.Paths(height)
    if height == 8:
        return hydra_bands.certificate()
    if height == 7:
        return hydra_seven.certificate()
    if height == 6:
        return hydra_six.certificate()
    if height == 5:
        proof = hr.Proof(5, hr.load())
        if not proof.valid():
            raise ArithmeticError("invalid height-five certificate")
        return proof
    p = hp.infer(3, 2, [(3, height)])
    if p is None:
        p = hp.infer_windows(starts(height))
    return p


def prefix(term):
    """All positive inputs for saturated H_{3,2} sources, None otherwise."""
    p = src.recognize(term)
    if p and (p.depth, p.copies) == (3, 2) and p.numerical_tail:
        return inf
    return None


def counts(limit=100, *, by_parts=False):
    """Marked-path decomposition by initial L leaf count and total leaves."""
    base = 2 + len(blc.encode(src.operator(3, 2)))
    out = Counter()
    for m in range(5, (limit-base)//4+1):
        for k in range(1, m-3):
            # j initial L steps, i later steps including the first R.
            # The latter path has >=3 more R steps after the first R.
            for j in range(1, k+1):
                for i in range(4, m-k+1):
                    choices = 2**(i-1)-sum(comb(i-1,h) for h in range(3))
                    out[(k, j) if by_parts else k] += choices * forests(k,j) * forests(m-k,i)
    return out


def forests(m, j):
    """Ordered lists of j full binary trees with m total leaves."""
    return j*comb(2*m-j, m)//(2*m-j)


def embeds(small, large):
    """Ordered, root-preserving embedding, with label lowering."""
    a, f = small
    b, g = large
    if a > b:
        return False
    remaining = iter(g)
    return all(any(embeds(child, x) for x in remaining) for child in f)


def doubled_seed(term):
    body = term[0]
    while isinstance(body, tuple) and len(body) == 2:
        if body[0] == (0, src.operator(3, 2)):
            return body[1] == (0, 0)
        body = body[0]
    return False


def core(term, n):
    """Six examples. A doubled seed annotates the positive atom separately.

    Return the saturated raw tree, excluding a possible final application
    to one more numeral. This function accepts only the six requested terms.
    """
    if n < 1 or term not in frontier():
        raise ValueError("expected a positive input to a frontier example")
    def build(t):
        if t == 0:
            return hs.leaf(0), -1
        # At m H B the positive index is n, even when B is m m.
        if t[0] == (0, src.operator(3, 2)):
            return hs.leaf(n), 0
        left, i = build(t[0])
        right, j = build(t[1])
        if i == 3:
            return left, 3
        if j >= 0:
            return hs.apply(left, right), j
        return hs.apply(left, right), i + 1 if i >= 0 else -1
    tree, depth = build(term[0])
    if depth != 3:
        raise AssertionError("incorrect saturation depth")
    return tree


def cover(n):
    """Cover the ordinary cores at n by pruning and copying at n+1."""
    if n < 2:
        raise ValueError("input one is handled by ordinary beta reduction")
    t, _ = hs.raw_step(hs.initial(n+1, 3), 3, 2, n+1)
    t, _ = hs.raw_step(t, 3, 2, n+1)
    # Keep one zero child under the last node at level three. Use one
    # of the other children as the zero that will duplicate this node.
    small = hs.initial(n, 3)
    small = hs.splice(small, (0,)*3, ((n, (hs.leaf(0), hs.leaf(0))),))
    if not embeds(small, t):
        raise ArithmeticError("first pruning")
    t, _ = hs.raw_step(small, 3, 2, n+1)
    for level in (3, 2):
        before = t
        t = hs.splice(t, hs.head(t)[:level], (hs.leaf(0),))
        if not embeds(t, before):
            raise ArithmeticError("pruning")
        t, _ = hs.raw_step(t, 3, 2, n+1)
    return t


def seed_step(n):
    """Expose the extra layer at the first differing positive seed."""
    if n < 1:
        raise ValueError("positive numeral required")
    before = hs.initial(1, 3)
    after, _ = hs.raw_step(before, 3, 2, n)
    target = hs.splice(before, (0,)*3, (hs.apply(hs.leaf(0), hs.leaf(0)),))
    return embeds(target, after)


def save(path):
    p = certificate(4)
    if not p.valid() or not set(starts(4)) <= p.states:
        raise ArithmeticError("cannot export an invalid certificate")
    with Path(path).open("w", newline="") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(("phase", "third", "second", "parent", "label", "priority"))
        for r, u in sorted(p.states):
            w.writerow((r, *u, p.ranks.get((r,u), 0)))


def check():
    for h in range(1, ARCHIVE_HEIGHT+1):
        p = certificate(h)
        if p:
            if not p.valid():
                raise ArithmeticError("invalid certificate")
            print(h, type(p).__name__, len(p.ranks), "ranks up to", max(p.ranks.values()))
        else:
            print(h, "unknown")
    if not certificate(9).valid():
        raise ArithmeticError("invalid path costs")
    print("All heights by directional path costs (note 340)")
    for t in frontier():
        print(blc.encode(t), src.recognize(t).result, "all positive inputs")
    print("by initial leaves", sorted(counts().items()))
    print("positive domains resolved", sum(counts().values()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", type=Path, help="write the height-four certificate")
    parser.add_argument("terms", nargs="*", help="closed BLC in the marked grammar")
    args = parser.parse_args()
    if args.save:
        save(args.save)
    if not args.terms:
        check()
    for bits in args.terms:
        t = blc.parse(bits)
        limit = prefix(t)
        if limit is None:
            print(bits, "outside the saturated two-copy class")
        else:
            print(bits, "at zero", src.recognize(t).state[1], "all positive inputs")
