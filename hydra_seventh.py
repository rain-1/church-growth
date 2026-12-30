"""Report 549. Enter a high run through two low physical frames."""
from collections import Counter
import buchholz as b
import check_buchholz as verify
import hydra_buchholz as h
import hydra_fifth as fifth
import hydra_fourth as fourth
import hydra_siblings as sib
import hydra_stack as hs
from hydra_projection import M, S, append


class Item(fifth.Item):
    """The first two consecutive D_i are stored at i, then at i+1."""
    def frames(self, i, depth):
        if self.v == i and depth < 2:
            tag = h.chain(i, 1-depth, hs.leaf(i+1))
            return [(i, (tag,))]
        return super().frames(i, depth)


class Proof(fifth.Proof):
    def top(self, i, x, frames, blocks, j):
        # fs[0] is the anchor, fs[1:m+1] the m nonterminal frames.
        m = len(blocks)-j-2
        if m < 2:
            return super().top(i, x, frames, blocks, j)
        d = blocks[j+1][2]-1
        fs = frames[d:d+m+1]
        _, full = h.focus(self.tree, d+1)
        w = full[0], full[1][:-1]
        a = hs.leaf(i+1)
        width = 3 + 4*(m-2)
        # At height three the mark is the terminal itself. No further
        # shift is needed, so the anchor needs no spare (LowEntry.short).
        cost = 1 if m == 2 else 2
        self.fan(d+2, cost*x+1)
        for left in reversed(range(x)):
            fresh = append(fs[0], *((w,)*(cost*left+1)))
            if m == 2:
                self.trim(d+1, h.spine(fs[1:], a))
                self.raw(d+3)
                self.trim(d, h.spine(fs, h.chain(i, 2, fresh)))
                d += m+width
                continue
            # The first mark is on frame 2, which can have label i.
            marked = [None]*(m+1)
            marked[m] = append(fs[m], a)
            self.trim(d+1, h.spine(fs[1:m], append(marked[m], S)))
            for k in reversed(range(2, m)):
                self.fan(d+k+2, 4)
                marked[k] = append(fs[k], marked[k+1], a)
                self.trim(d+k, append(marked[k], S, S))
            self.trim(d, h.spine([append(fresh, S), fs[1]], marked[2]))
            self.raw(d+3)
            prefix = append(fs[2], marked[3])
            self.trim(d, h.spine([fs[0], fs[1], prefix], h.chain(i, 2, append(fresh, S))))
            payload = fresh
            for r in (2, 1, 0):
                self.fan(d+4+r, 3)
                if r:
                    payload = i, (payload,)
                    self.trim(d+2+r, append(payload, S))
                else:
                    self.trim(d+2, append(prefix, payload, S, S))
            self.shift(fs, d, marked, None, resume=(2, payload))
            self.trim(d, h.spine(fs, h.chain(i, width-1, fresh)))
            d += m+width
        self.trim(d, h.spine(fs, a))
        self.raw(d+m+1)
        self.trim(d+m+1, h.chain(1, 2, S))
        self.fan(d+m+3, 2)
        self.fan(d+m+2, 3)
        self.trim(d+m, append(fs[m], (1, (S,)), S, S))
        return width


def row(i):
    z = ()
    for _ in range(7):
        z = ((i, z),)
    return ((0, z),)


def six(i, z):
    for _ in range(6):
        z = Item(i, (z,))
    return z


def code(i, x):
    z = sib.UNIT
    for _ in range(x):
        z = Item(i-1, (six(i, z),), 4)
    result = (Item(0, (six(i, z),), 12),)
    if h.value(result) != b.step(row(i), x):
        raise ValueError("unexpected first branch")
    return result


def project(n, x, operand=M):
    if n < 5 or not 2 <= x <= max(n**n, len(operand[1])):
        raise ValueError("unsupported request")
    i = n-4
    result = code(i, x)
    trigger = h.chain(i+1, 2, hs.leaf(i+2))
    p, before, frames, d, _ = fourth.prepare(n, x, operand, Proof, result,
                                            first=trigger, count=3*x+5)
    low = hs.leaf(i)
    for left in reversed(range(x+1)):
        p.raw(d+2)
        p.trim(d+5, S)
        p.fan(d+5, 2)
        # One copy for the first tag, one containing the second tag.
        p.raw(d+7)
        stock = append(low, *((trigger,)*(3*left+2)))
        p.trim(d-1, h.spine(frames[d-1:d+9], stock))
        d += 10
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
    print(sum(counts.values()), "minimum-width branch checks", dict(counts))
    for height in range(1, 7):
        body = ()
        for _ in range(height):
            body = (Item(2, body),)*2
        items = (Item(0, body),)*2
        if not b.ot(h.value(items)):
            raise ValueError("invalid test row")
        p = Proof(hs.apply(sib.listing(items, 2), M), 2)
        _, kind = p.step(items, 2, 2)
        print(kind, "with waiting siblings", dict(p.counts))
    items = (Item(0, (six(2, Item(1, (), 1)),)),)
    p = Proof(hs.apply(sib.listing(items, 2), M), 2)
    _, kind = p.step(items, 2, 3)
    print("single-node terminal", kind, dict(p.counts))


if __name__ == "__main__":
    audit()
