"""Report 543. A bare terminal at the fourth high position.
Replay every projection as an independent application proof.
"""
import buchholz as b
import check_buchholz as verify
import hydra_buchholz as h
import hydra_siblings as sib
import hydra_stack as hs
from hydra_projection import M, S, append


class Bare(sib.Item):
    def raw(self, i, depth):
        if self.children or self.v != i or depth != 3:
            raise ValueError("expected terminal at fourth high position")
        return hs.leaf(i+1)

    def frames(self, i, depth):
        return [self.raw(i, depth)]


class Proof(sib.Proof):
    def top(self, i, x, frames, blocks, j):
        if len(blocks)-j-1 < 4:
            return super().top(i, x, frames, blocks, j)
        if len(blocks)-j-1 != 4 or not isinstance(blocks[-1][1], Bare):
            raise ValueError("bad fourth terminal")
        d = blocks[j+1][2]-1
        self.stock_shift(frames, d, 3, x)
        return 12

    def stock_shift(self, frames, d, m, x):
        """Keep x+1 copies of the first frame. Its last descendant
        supplies a mark even if that terminal has no children at all."""
        if m < 2:
            raise ValueError("two nonterminal frames required")
        fs = frames[d:d+m+1]
        low = fs[0][0]
        _, full = h.focus(self.tree, d+1)
        spent = full[0], full[1][:-1]
        a = hs.leaf(low+1)
        self.fan(d+2, x+1)
        for left in reversed(range(x)):
            fresh = append(fs[0], *((spent,)*(left+1)))
            marked = [None]*(m+1)
            marked[m] = append(fs[m], a)
            self.trim(d+1, h.spine(fs[1:m], append(marked[m], S)))
            for k in reversed(range(m)):
                self.fan(d+k+2, 4)
                child = marked[k+1]
                marked[k] = append(fs[k] if k else fresh, child, hs.leaf(child[0]))
                self.trim(d+k, append(marked[k], S, S))
            self.shift(fs, d, marked, fresh, frames[d-1] if left == x-1 else None)
            self.trim(d, h.spine(fs, h.chain(low, 4*m-1, fresh)))
            d += 5*m
        self.trim(d, h.spine(fs, a))
        self.raw(d+m+1)
        self.trim(d+m+1, h.chain(1, 2, S))
        self.fan(d+m+3, 2)
        self.fan(d+m+2, 3)
        self.trim(d+m, append(fs[m], (1, (S,)), S, S))


def code(i, t):
    terms = (Bare(i),)*t
    for _ in range(3):
        terms = (sib.Item(i, terms),)
    result = (sib.Item(0, terms, 9),)
    if t < 1 or i < 1 or not b.ot(h.value(result)):
        raise ValueError("invalid row")
    return result


def generator(i):
    a, r = hs.leaf(i+1), hs.leaf(i+2)
    return append(a, append(r, a, r, S))


def launch(n, zeros):
    if n < 5 or zeros < 0:
        raise ValueError("unsupported launch")
    before = hs.initial(n, 3)
    p = Proof(before, n)
    p.raw(3)
    p.trim(4, hs.leaf(n-1))
    p.raw(4)
    p.raw(6)
    p.fan(5, zeros+1)
    target = append(generator(n-4), *((M,)*zeros))
    p.trim(3, target)
    verify.verify(before, h.chain(0, 3, target), p.log, n, 2)
    return p


def prepare(n, x, operand, proof, result, *, first=None, count=None):
    """Build the staircase. The final fan defaults to x+4 tagged triggers."""
    i = n-4
    a, r = hs.leaf(i+1), hs.leaf(i+2)
    before = hs.apply(generator(i), operand)
    p = proof(before, n)
    p.fan(3, i+5)
    d = 1
    for _ in range(i+1):
        p.raw(d+2)
        p.trim(d+3, a)
        p.raw(d+3)
        d += 5
    frames, _ = sib.path(result, i)
    # Ready path with one high trigger. Propagate the request down.
    trigger = first or append(frames[d], append(frames[d+1], r))
    p.trim(1, h.spine(frames[1:d], append(trigger, S, S)))
    p.up(frames, d)
    _, root = h.focus(p.tree, 1)
    p.trim(1, (1, root[1][:-2]))
    for k in range(2, d+1):
        p.fan(k+1, count if k == d and count is not None else x+4)
    return p, before, frames, d, trigger


def project(n, x, operand=M):
    if n < 5 or not 2 <= x <= max(n**n, len(operand[1])):
        raise ValueError("unsupported request")
    i = n-4
    a = hs.leaf(i+1)
    result = code(i, x)
    p, before, frames, d, _ = prepare(n, x, operand, Proof, result)
    # Copy the low parent with x waiting children into the last high
    # position. Trim the copy to a numeral with x zero arguments.
    p.raw(d+2)
    p.trim(d+4, append(M, *((M,)*x)))
    for k in range(x):
        p.raw(d+5)
        p.trim(d+3, append(a, *((M,)*(k+1)), append(M, *((M,)*(x-k-1)))))
    # Every active zero creates n copies. Keep the last and one
    # earlier high leaf per step, then the whole final batch.
    for k in range(x):
        p.raw(d+4)
        p.trim(d+2, append(a, *((a,)*(k+1)), append(a, *((M,)*(x-k)))))
    p.raw(d+4)
    p.trim(d+2, append(frames[d+2], a, S, S))
    p.up(frames, d+2)
    target = sib.listing(result, i)
    p.trim(1, target)
    verify.verify(before, hs.apply(target, operand), p.log, n, 2)
    return p, result


def audit():
    for n in (5, 6, 7, 8, 12):
        start = launch(n, n)
        for x in (2, n):
            p, items = project(n, x)
            kinds = []
            for _ in range(3):
                items, kind = p.step(items, n-4, x)
                kinds.append(kind)
            print(n, x, kinds, dict(p.counts))
    # Distinguish the two hidden assumptions of a bare mark and a
    # funded request. An incomplete physical certificate must fail too.
    for run in (lambda: Bare(2, (sib.UNIT,)).raw(2, 3),
                lambda: project(5, 5**5+1),
                lambda: verify.verify(hs.initial(12, 3), start.tree, start.log[:-1], 12, 2)):
        try:
            run()
        except ValueError:
            continue
        raise AssertionError("invalid test accepted")
    print("Three rejections passed")


if __name__ == "__main__":
    audit()
