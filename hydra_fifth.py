"""Report 544. Retain the active high path in every waiting sibling."""
from collections import Counter

import buchholz as b
import check_buchholz as verify
import hydra_buchholz as h
import hydra_fourth as fourth
import hydra_siblings as sib
import hydra_stack as hs
from hydra_projection import M, S, append


class Item(sib.Item):
    def frames(self, i, depth):
        if self.v == i and depth >= 2:
            return [hs.leaf(i+1)]
        if self.v == i-1 and self.width == 1:
            return [hs.leaf(i)]
        return super().frames(i, depth)


class Proof(fourth.Proof):
    def top(self, i, x, frames, blocks, j):
        m = len(blocks)-j-2
        if m < 2:
            return super().top(i, x, frames, blocks, j)
        self.stock_shift(frames, blocks[j+1][2]-1, m, x)
        return 4*m


def row(i):
    z = ()
    for _ in range(5):
        z = ((i, z),)
    return ((0, z),)


def four(i, z):
    for _ in range(4):
        z = Item(i, (z,))
    return z


def code(i, x):
    z = sib.UNIT
    for _ in range(x):
        z = Item(i-1, (four(i, z),), 1)
    result = (Item(0, (four(i, z),), 9),)
    if h.value(result) != b.step(row(i), x):
        raise ValueError("unexpected first branch")
    return result


def project(n, x, operand=M):
    if n < 5 or not 2 <= x <= max(n**n, len(operand[1])):
        raise ValueError("unsupported request")
    i = n-4
    result = code(i, x)
    p, before, frames, d, trigger = fourth.prepare(n, x, operand, Proof, result)
    # Copy the preceding low frame with the earlier triggers inside.
    # After x+1 firings the final two triggers pay for a compact unit.
    for left in reversed(range(x+1)):
        p.raw(d+2)
        stock = append(hs.leaf(i), *((trigger,)*(left+2)))
        p.trim(d-1, h.spine(frames[d-1:d+4], stock))
        d += 5
    p.trim(d-1, append(S, S, S))
    p.up(frames, d-1)
    target = sib.listing(result, i)
    p.trim(1, target)
    verify.verify(before, hs.apply(target, operand), p.log, n, 2)
    return p, result


def encode(term, i):
    return tuple(Item(v, encode(cs, i), 1 if v == i-1 else 5) for v, cs in term)


def audit():
    for n in (5, 6, 7, 8, 12):
        for x in (2, n):
            p, items = project(n, x)
            kinds = []
            for _ in range(4):
                items, kind = p.step(items, n-4, x)
                kinds.append(kind)
            print(n, x, kinds, dict(p.counts))
    counts = Counter()
    for size in range(1, 6):
        for term in sib.terms(size):
            if term[0][0]:
                continue
            items = encode(term, 2)
            v = append(M, *((M,)*5))
            for x in (2, 5):
                p = Proof(hs.apply(sib.listing(items, 2), v), 2)
                _, kind = p.step(items, 2, x)
                counts[kind] += 1
    print(sum(counts.values()), "branches at minimum width", dict(counts))
    # No special treatment for length four in the transfer.
    for height in (3, 4, 5, 8, 12):
        body = ()
        for _ in range(height):
            body = (Item(2, body),)*2
        items = (Item(0, body),)*2
        if not b.ot(h.value(items)):
            raise ValueError("invalid test row")
        p = Proof(hs.apply(sib.listing(items, 2), M), 2)
        _, kind = p.step(items, 2, 2)
        print(kind, "with waiting siblings", dict(p.counts))
    # Lower carry through a full cluster. The terminal has only one node.
    items = (Item(0, (four(2, Item(1, (), 1)),)),)
    p = Proof(hs.apply(sib.listing(items, 2), M), 2)
    _, kind = p.step(items, 2, 3)
    print("single-node terminal", kind, dict(p.counts))


if __name__ == "__main__":
    audit()
