"""Compile an iterated Buchholz branch to raw hydra moves. Reports 353, 354 and 362."""
from collections import Counter
from dataclasses import dataclass
from functools import cached_property

import buchholz as b
import hydra_stack as hs
from hydra_projection import M, S, append

WIDTH = 5


def contains(large, small):
    if large is small:
        return True
    b, children = large
    a, targets = small
    if b < a or len(children) < len(targets):
        return False
    available = iter(reversed(children))
    for target in reversed(targets):
        for child in available:
            if contains(child, target):
                break
        else:
            return False
    return True


def focus(tree, depth):
    parents = []
    for _ in range(depth):
        parents.append(tree)
        tree = tree[1][-1]
    return parents, tree


def replace_last(parents, forest):
    for a, cs in reversed(parents):
        forest = ((a, cs[:-1] + forest),)
    tree, = forest
    return tree


def chain(label, size, inside):
    for _ in range(size):
        inside = label, (inside,)
    return inside


@dataclass(frozen=True)
class Block:
    v: int
    children: tuple = ()
    width: int = WIDTH   # first rung only. Zero denotes the compact unit.

    @cached_property
    def principal(self):
        return self.v, tuple(t.principal for t in self.children)

    def labels(self, top):
        if not self.width:
            if self.v or self.children:
                raise ValueError("compact non-unit")
            return [1]
        if not (0 <= self.v <= top and self.width >= WIDTH):
            raise ValueError("bad block or insufficient ceiling")
        return [self.v+1] * self.width + [
            j+1 for j in range(self.v+1, top+1) for _ in range(WIDTH)]

    def raw(self, top):
        children = tuple(t.raw(top) for t in self.children)
        for label in reversed(self.labels(top)):
            children = ((label, children + (S,)),)
        return children[0]


def encode(a):
    return tuple(Block(v, encode(cs)) for v, cs in a)


def value(code):
    return tuple(t.principal for t in code)


def listing(code, top):
    return 1, tuple(t.raw(top) for t in code) + (S,)


def path(code, top):
    """Describe the spent spine, with raw positions numbered from depth 1."""
    frames, blocks = [None], []
    label = 1
    while code:
        node = code[-1]
        frames.append((label, tuple(t.raw(top) for t in code[:-1])))
        labels = node.labels(top)
        blocks.append((code[:-1], node, len(frames)))
        frames.extend((j, ()) for j in labels[:-1])
        label = labels[-1]
        code = node.children
    return frames, blocks


def plug(blocks, children):
    for waiting, node, _ in reversed(blocks):
        children = waiting + (Block(node.v, children, node.width),)
    return children


def spine(frames, subtree):
    for frame in reversed(frames):
        subtree = append(frame, subtree)
    return subtree


class Proof:
    """Primitive proof moves. Keep a log that a second checker can replay."""

    def __init__(self, tree, n, copies, record=False):
        if n < 2 or type(copies) is not int or copies < 2:
            raise ValueError("need n >= 2 and at least two copies")
        self.tree, self.n, self.c = tree, n, copies
        self.counts = Counter()
        self.log = [] if record else None

    def save(self, *move):
        self.counts[move[0]] += 1
        if self.log is not None:
            self.log.append(move)

    def trim(self, d, small):
        parents, current = focus(self.tree, d)
        if not contains(current, small):
            raise ValueError(f"unavailable edit at depth {d}, after {self.counts}")
        self.tree = replace_last(parents, (small,))
        self.save("trim", d, small)

    def raw(self, d):
        if len(hs.head(self.tree)) != d:
            raise ValueError("wrong active depth")
        self.tree, saved = hs.raw_step(self.tree, 3, self.c, self.n)
        if saved:
            raise ValueError("unexpected outer readout")
        self.save("raw", d)

    def fan(self, d, count):
        """Uniform bound for all c >= 2. See 342, 353 and 362."""
        parents, (label, children) = focus(self.tree, d)
        if children or d < 3 or label < 1 or count < 1:
            raise ValueError(f"invalid fan at {d}")
        budget = max(self.n ** self.n, len(parents[-3][1])-1)
        # Each step of the loop removes one digit, even for large budgets.
        q = count - 1
        while q and budget:
            q //= self.n
            budget -= 1
        if q:
            raise ValueError("insufficient waiting siblings")
        a, cs = parents.pop()
        self.tree = replace_last(parents, ((a, cs[:-1]),) * count)
        self.save("fan", d, count)

    def up(self, frames, d, stop=1, multiple=None, x=1):
        """Return along spent frames. Keep one spare and one disposable."""
        for j in range(d, stop, -1):
            _, t = focus(self.tree, j)
            if t[1][-2:] != (S, S):
                raise ValueError("missing return leaves")
            ready = t[0], t[1][:-1]
            k = x if j == multiple else 1
            self.fan(j+1, k+2)
            self.trim(j-1, append(frames[j-1], *((ready,)*k), S, S))

    def shift(self, fs, d, marked, stock, outer=None, *, resume=None):
        """Move along a marked path, optionally resuming with (position, payload)."""
        low, m = fs[0][0], len(fs)-1
        start, payload = resume or (0, None)
        for j in range(start, m):
            parent = fs[j-1] if j else (outer or (low, ()))
            i = d+j
            self.fan(i+1, 2)
            stored = stock if not j else (low, (payload,))
            working = append(fs[j], marked[j+1])
            self.trim(i-1, append(parent, append(stored, S), working))
            self.raw(i+2)
            # The third ancestor supplied the stored sibling. Discard
            # its other branches and bring a disposable back up the links.
            prefix = fs[j+1]
            if j+1 < m:
                prefix = append(prefix, marked[j+2])
            packet = chain(low, self.c+1, append(stored, S))
            self.trim(i-1, append(parent, append(fs[j], append(prefix, packet))))
            payload = stored
            for r in reversed(range(self.c+2)):
                self.fan(i+3+r, 3)
                if r:
                    payload = low, (payload,)
                    self.trim(i+1+r, append(payload, S))
                else:
                    self.trim(i+1, append(prefix, payload, S, S))

    def carry(self, frames, d, m, x):
        """Nonempty path. Shift a stored copy one frame at a time."""
        fs = frames[d:d+m+1]
        low = fs[0][0]
        p = low + 1
        end = d+m+1
        self.fan(end+1, x+3)   # forwards the request to the next fan
        self.fan(end+2, x+2)
        self.trim(d-1, append(frames[d-1], spine(fs, (p, (S,)*(x+2)))))
        for left in reversed(range(x)):
            # Lift one token up the path, leaving a fireable mark at each level.
            marked = [None] * (m+2)
            marked[-1] = p, (S,)*(left+2)
            for j in reversed(range(m+1)):
                self.fan(d+j+2, 4)
                child = marked[j+1]
                marked[j] = append(fs[j], child, hs.leaf(child[0]))
                self.trim(d+j, append(marked[j], S, S))
            self.shift(fs, d, marked, marked[0])
            width = m*(self.c+2)
            fresh = spine(fs, (p, (S,)*(left+2)))
            self.trim(d, spine(fs, chain(low, width-1, fresh)))
            d += m + width
        self.fan(d+m+2, 3)
        self.trim(d+m, append(fs[-1], (1, (S,)), S, S))

    def project(self, code, top, x):
        """Start with list(code) V. V must pay for x via the outer fan."""
        a = value(code)
        target = b.step(a, x)
        frames, blocks = path(code, top)
        pre, leaf, end = blocks[-1]
        if self.tree[1][-1] != listing(code, top):
            raise ValueError("missing active code")
        self.trim(1, (1, listing(code, top)[1][:-1]))
        if len(blocks) == 1:
            self.trim(2, (1, (S,)))
            self.fan(3, x+1)
            new = pre
            self.trim(1, append(listing(new, top), *((M,)*x)))
        else:
            for j in range(2, end):
                self.fan(j+1, x+4)
            if leaf.v == 0:
                self.trim(end, (1, (S,)))
                self.fan(end+1, 2)
                more, parent, start = blocks[-2]
                atom = Block(parent.v, pre, parent.width)
                new = plug(blocks[:-2], more + (atom,)*x)
                self.up(frames, end-1, multiple=start, x=x)
            else:
                u = leaf.v - 1
                j = max(j for j, (_, node, _) in enumerate(blocks[:-1]) if node.v <= u)
                _, anchor, start = blocks[j]
                d = start + anchor.width - 1 + WIDTH*(u-anchor.v)
                m = end - d - 1
                if m < WIDTH:
                    raise ValueError("missing high rung")
                width = m*(self.c+2)
                z = Block(0, (), 0)
                for _ in range(x):
                    z = Block(u, plug(blocks[j+1:-1], pre + (z,)), width)
                new = plug(blocks[:-1], pre + (z,))
                self.carry(frames, d, m, x)
                after, _ = path(new, top)
                self.up(after, len(after)-1)
            self.trim(1, listing(new, top))
        if value(new) != target:
            raise ValueError("wrong logical branch")
        return new


def launch(n, t, c, i=None, zeros=None, record=False):
    """Project X_t M M M to (M^[zeros] list(D_0 D_i 0)) M M M."""
    ceiling = t - (4 if c == 2 else 3 if c == 3 else 2)
    i = ceiling-1 if i is None else i
    zeros = n if zeros is None else zeros
    if not (1 <= i < ceiling and zeros >= 0):
        raise ValueError("ladder outside launch budget")
    code = encode(b.diagonal(i))
    target = listing(code, i)
    proof = Proof(hs.initial(t, 3), n, c, record)
    proof.raw(3)
    if c >= 4:
        # Four links reach depth six after just one decrement. At c=4
        # the copied ancestor itself supplies the final zero.
        proof.trim(7, M)
        proof.raw(7)
    else:
        if c == 2:
            proof.trim(4, hs.leaf(t-1))
            proof.raw(4)
        proof.trim(5, hs.leaf(t-2 if c == 2 else t-1))
        proof.raw(5)
        if c == 2:
            proof.raw(7)
        else:
            proof.trim(7, hs.leaf(t-2))
            proof.fan(7, 2)
    proof.fan(6, 2)
    proof.trim(4, (ceiling+1, ((ceiling+1, (hs.leaf(ceiling+1),)), S)))
    depth = WIDTH*(i+2)
    k = (depth+2 + c+2)//(c+3)
    proof.fan(5, k)
    chunk = chain(ceiling+1, 2, hs.leaf(ceiling+1))
    proof.trim(3, (ceiling, (chunk,)*k))
    d = 3
    for r in reversed(range(k)):
        proof.raw(d+3)
        proof.trim(d, chain(ceiling, c+3, (ceiling, (chunk,)*r)))
        d += c+3
    labels = [1] + code[0].labels(i) + code[0].children[0].labels(i)
    frames = [None]*3 + [hs.leaf(j) for j in labels]
    proof.trim(3, spine(frames[3:], (1, (S,))))
    proof.fan(depth+5, 2)
    proof.up(frames, depth+3, stop=4)
    proof.fan(5, zeros+2)
    proof.trim(3, append(target, *((M,)*zeros)))
    return proof


if __name__ == "__main__":
    for c in (2, 3):
        t = 16
        i = 11 if c == 2 else 12
        z = encode(b.diagonal(i))
        p = launch(2, t, c, i)
        print(f"{c} copies, height {t}, D_0 D_{i} 0", dict(p.counts))
        for x in (4, 4):
            q = Proof(hs.apply(listing(z, i), M), 2, c)
            z = q.project(z, i, x)
            print("  one branch at", x, dict(q.counts))
