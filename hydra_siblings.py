"""Report 539. A horizontal code for top clusters of up to three.
The finite checks use the independent application verifier in check_buchholz.
"""
from collections import Counter
from dataclasses import dataclass
from functools import cached_property, lru_cache

import buchholz as b
import check_buchholz as verify
import hydra_buchholz as h
import hydra_stack as hs
from hydra_projection import M, S, append


@dataclass(frozen=True)
class Item:
    v: int
    children: tuple = ()
    width: int = 5

    @cached_property
    def principal(self):
        return self.v, h.value(self.children)

    def frames(self, i, depth):
        """One-node top, ordinary staircase, or compact unit."""
        if self.v == i:
            if depth not in (0, 1, 2):
                raise ValueError("four consecutive top constructors")
            tag = h.chain(i+1, 1-depth, hs.leaf(i+1)) if depth < 2 else S
            return [(i+1, (tag,))]
        if not self.width and not self.v and not self.children:
            return [S]
        if not 0 <= self.v < i or self.width < (2 if self.v == i-1 else 5):
            raise ValueError("invalid staircase")
        return [hs.leaf(self.v+1)] * self.width + [
            hs.leaf(j) for j in range(self.v+2, i+1) for _ in range(5)]

    def raw(self, i, depth):
        sub = depth+1 if self.v == i else 0
        parts = tuple(p.raw(i, sub) for p in self.children)
        for frame in reversed(self.frames(i, depth)):
            parts = (append(frame, *parts, S),)
        return parts[0]


UNIT = Item(0, (), 0)


def listing(items, i):
    return 1, tuple(p.raw(i, 0) for p in items) + (S,)


def path(items, i):
    """Output spent frames including each top tag as a waiting sibling."""
    frames, blocks = [None], []
    last = S
    depth = 0
    while items:
        node = items[-1]
        frames.append(append(last, *(p.raw(i, depth) for p in items[:-1])))
        blocks.append((items[:-1], node, len(frames)))
        parts = node.frames(i, depth)
        frames.extend(parts[:-1])
        last = parts[-1]
        depth = depth+1 if node.v == i else 0
        items = node.children
    return frames, blocks


def plug(blocks, children):
    for pre, p, _ in reversed(blocks):
        children = pre + (type(p)(p.v, children, p.width),)
    return children


class Proof(h.Proof):
    def __init__(self, tree, n):
        super().__init__(tree, n, 2, record=True)

    def top(self, i, x, frames, blocks, j):
        """Copy the anchor and preserve every nonterminal top frame."""
        d = blocks[j+1][2]-1
        segment = frames[d+1:]
        n_top = len(segment)+1
        if n_top not in (1, 2, 3):
            raise ValueError("bad top stack")
        anchor = frames[d]
        full = blocks[j+1][1].raw(i, 0)
        spent = full[0], full[1][:-1]
        width = 6-n_top
        self.fan(d+2, x+3)
        for remaining in reversed(range(x)):
            # An isolated top terminal needs both nodes of its tag.
            trigger = h.chain(segment[0][0] if segment else spent[0],
                              3-n_top, hs.leaf(i+1))
            self.trim(d+1, h.spine(segment, trigger))
            self.raw(d+3)
            fresh = append(anchor, *((spent,)*(remaining+3)))
            shell = h.chain(i, width-1, fresh)
            self.trim(d, h.spine([anchor]+segment, shell))
            d += 5
        if n_top > 1:
            # There is a ready terminal inside the last spent root.
            self.trim(d+1, h.spine(segment, blocks[-1][1].raw(i, n_top-1)))
            self.fan(d+n_top+1, 3)
        prefix = [anchor]+segment
        self.trim(d, h.spine(prefix[:-1], append(prefix[-1], (1, (S,)), S, S)))
        return width

    def step(self, items, i, x):
        before = self.tree
        start = len(self.log)
        operand = before[0], before[1][:-1]
        if before != hs.apply(listing(items, i), operand):
            raise ValueError("unexpected code")
        if not (2 <= x <= max(self.n**self.n, len(operand[1]))):
            raise ValueError("unfunded request")
        goal = b.step(h.value(items), x)
        frames, blocks = path(items, i)
        pre, leaf, end = blocks[-1]
        self.trim(1, (1, listing(items, i)[1][:-1]))
        if len(blocks) == 1:
            kind = "successor"
            self.trim(2, (1, (S,)))
            self.fan(3, x+1)
            new = pre
            output = append(listing(new, i), *((M,)*x))
        else:
            high = leaf.v == i
            if high:
                j = max(t for t, (_, v, _) in enumerate(blocks) if v.v < i)
                end = blocks[j+1][2]
            if not high and leaf.v:
                u = leaf.v-1
                j = max(t for t, (_, v, _) in enumerate(blocks[:-1]) if v.v <= u)
                _, anchor, pos = blocks[j]
                base = pos + anchor.width-1 + 5*(u-anchor.v)
                span = end-base-1
                if leaf.width == 1:
                    end = base+1
            for d in range(2, end):
                self.fan(d+1, x+4)
            if not leaf.v:
                more, parent, base = blocks[-2]
                kind = "repeat top" if parent.v == i else "repeat"
                self.trim(end, (1, (S,)))
                self.fan(end+1, 2)
                shortened = type(parent)(parent.v, pre, parent.width)
                new = plug(blocks[:-2], more + (shortened,)*x)
                self.up(frames, end-1, multiple=base, x=x)
            else:
                u = leaf.v-1
                if high:
                    kind = "top "+str(len(blocks)-j-1)
                    width = self.top(i, x, frames, blocks, j)
                else:
                    crosses = any(p.v == i for _, p, _ in blocks[j+1:-1])
                    kind = "carry through top" if crosses else "carry"
                    width = 4*span
                    if leaf.width == 1:
                        self.stock_shift(frames, base, span, x)
                    else:
                        self.carry(frames, base, span, x)
                z = UNIT
                for _ in range(x):
                    z = Item(u, plug(blocks[j+1:-1], pre + (z,)), width)
                new = plug(blocks[:-1], pre + (z,))
                fresh, _ = path(new, i)
                self.up(fresh, len(fresh)-1)
            output = listing(new, i)
        self.trim(1, output)
        if h.value(new) != goal:
            raise ValueError("wrong ordinal substitution")
        verify.verify(before, hs.apply(output, operand), self.log[start:], self.n, 2)
        return new, kind


def row(i):
    """D_0 D_i^4 0."""
    term = ()
    for _ in range(4):
        term = ((i, term),)
    return ((0, term),)


def prepared(i, x):
    z = UNIT
    for _ in range(x):
        for _ in range(3):
            z = Item(i, (z,))
        z = Item(i-1, (z,), 2)
    for _ in range(3):
        z = Item(i, (z,))
    result = (Item(0, (z,), 9),)
    if h.value(result) != b.step(row(i), x):
        raise ValueError("unexpected first branch")
    return result


def generator(i):
    if i < 1:
        raise ValueError("positive index required")
    a = i+1
    t = hs.leaf(a)
    return a, ((a, (t, (a, (t, t)), S)),)


def launch(n, zeros):
    if n < 5 or zeros < 0:
        raise ValueError("unsupported launch")
    before = hs.initial(n, 3)
    p = Proof(before, n)
    p.raw(3)
    p.trim(4, hs.leaf(n-1))
    p.raw(4)
    p.trim(5, hs.leaf(n-2))
    p.raw(5)
    p.raw(7)
    p.fan(6, 4)
    q = generator(n-4)
    p.trim(4, append(q[1][0], S))
    p.fan(5, zeros+1)
    target = append(q, *((M,)*zeros))
    p.trim(3, target)
    verify.verify(before, h.chain(0, 3, target), p.log, n, 2)
    return p


def project(i, n, x, operand=M):
    if not 2 <= x <= max(n**n, len(operand[1])):
        raise ValueError("unfunded request")
    q = generator(i)
    before = hs.apply(q, operand)
    p = Proof(before, n)
    # Keep one earlier branch at the repeated root for its two-node tag.
    k = i+x+3
    d = 1
    p.fan(3, k)
    for _ in range(k-1):
        p.raw(d+3)
        d += 5
    code = prepared(i, x)
    frames, _ = path(code, i)
    p.trim(1, h.spine(frames[1:], h.chain(1, 2, S)))
    p.fan(len(frames)+2, 2)
    p.up(frames, len(frames))
    result = listing(code, i)
    p.trim(1, result)
    verify.verify(before, hs.apply(result, operand), p.log, n, 2)
    return p, code


def encode(term, i):
    return tuple(Item(v, encode(cs, i), 2 if v == i-1 else 5) for v, cs in term)


@lru_cache(None)
def terms(size):
    if not size:
        return ((),)
    return tuple(((v, body),) + tail for k in range(size)
                 for body in terms(k) for tail in terms(size-1-k)
                 for v in range(tail[0][0] if tail else 0, 3)
                 if b.ot(((v, body),) + tail))


def fits(term, i, depth=0):
    return depth <= 3 and all(
        v <= i and fits(cs, i, depth+1 if v == i else 0)
        for v, cs in term)


def audit():
    for n in (5, 6, 7, 8, 12):
        start = launch(n, n)
        for x in (2, n):
            p, code = project(n-4, n, x)
            first = p.counts.copy()
            steps = []
            for _ in range(3):
                code, kind = p.step(code, n-4, x)
                steps.append(kind)
            print(f"n={n} x={x} branch={dict(first)} {steps} total={dict(p.counts)}")
    counts = Counter()
    seen = 0
    for size in range(1, 6):
        for a in terms(size):
            if a[0][0] or not fits(a, 2):
                continue
            seen += 1
            for x in (2, 5):
                code = encode(a, 2)
                v = M if x == 2 else append(M, *((M,)*5))
                p = Proof(hs.apply(listing(code, 2), v), 2)
                code, kind = p.step(code, 2, x)
                counts[kind] += 1
                if not fits(h.value(code), 2):
                    raise AssertionError("left cluster grammar")
    print(f"{seen} source terms, {sum(counts.values())} branches: {dict(counts)}")
    # Carry through a three-node top cluster. Every ancestor has nonempty
    # waiting arguments. Re-use the returned code in two further edits.
    body = (Item(1, (), 2),)*2
    for _ in range(3):
        body = (Item(2, body),)*2
    code = (Item(0, body),)*2
    p = Proof(hs.apply(listing(code, 2), M), 2)
    kinds = []
    for _ in range(3):
        code, kind = p.step(code, 2, 2)
        kinds.append(kind)
    print("Three nested tops with waiting siblings:", kinds, dict(p.counts))
    # Reject four tops, an unaffordable request and an altered certificate.
    bad = encode(row(2), 2)
    if fits(row(2), 2):
        raise AssertionError("bad grammar test")
    for run in (lambda: listing(bad, 2), lambda: project(3, 2, 5),
                lambda: verify.verify(hs.initial(12, 3), start.tree, start.log[:-1], 12, 2)):
        try:
            run()
        except ValueError:
            continue
        raise AssertionError("accepted invalid test")
    print("Three rejections passed")


if __name__ == "__main__":
    audit()
