"""Report 359b. Random local checks of the linear-paint construction.

Frames are physical nodes in outermost-to-innermost order. The second
field of each frame holds all waiting children, encoded here by explicit
disjoint side chains. Copying is performed before choosing any new
boundaries. This tests local moves, not ordinal descent or reachability.
"""
from collections import Counter
from functools import lru_cache
from random import Random


def require(cond):
    if not cond:
        raise AssertionError("invalid physical simulation")


def edge(p, s):
    return (s[1] <= p[0]+3 and p[1] <= s[0]+4 and
            p[2] <= s[1]+1 and p[0] <= s[2]+1)


def box(s):
    return 0 <= s[0] <= s[2] <= s[1] <= s[0]+3


@lru_cache(None)
def options(h, s, upward):
    return [(v, v+b, v+c) for v in range(max(0, s[0]-4), min(10*h, s[0]+4)+1)
            for b in range(4) for c in range(b+1)
            if (edge((v, v+b, v+c), s) if upward else edge(s, (v, v+b, v+c)))]


def mass(frames):
    return sum(1+sum(map(len, side)) for _, side in frames)


def check(h, chain, s, raw, parent):
    require(len(chain) >= h and box(s) and 10*raw <= s[0] <= 10*h)
    require(edge(parent, s) and all(not side for _, side in chain[:-1]))
    for idx, (paint, _) in enumerate(chain):
        require(s[0] <= paint <= 10*h and (idx >= raw or parent[0] <= paint))


def build(frames, children=()):
    for v, side in reversed(frames):
        waiting = tuple(build([(x, ()) for x in chain]) for chain in side)
        children = ((v, waiting+children),)
    return children[0]


def repeat(tree, n):
    # Replace the final zero leaf's residual parent by n copies.
    path = []
    while tree[1]:
        path.append((tree[0], tree[1][:-1]))
        tree = tree[1][-1]
    require(tree == (0, ()))
    parent = path.pop()
    while path:
        v, side = path.pop()
        parent = (v, side+(parent,)*n)
        n = 1
    return parent


def trim_last_to_zero(tree):
    # At the nearest fork retain the first duplicate. Delete every
    # child of its sibling, then lower the sibling's root to zero.
    v, side = tree
    if len(side) == 1:
        return v, (trim_last_to_zero(side[0]),)
    require(len(side) == 2 and side[0] == side[1])
    return v, (side[0], (0, ()))


def sample(rng, hist):
    h = rng.randint(1, 5)
    i = rng.randrange(h)
    head = (10*(i+1),)*3
    a = rng.choice(options(h, head, True))
    b = rng.choice(options(h, a, True))
    w = rng.choice(options(h, b, True))
    r = rng.choice(options(h, w, True))
    # Reserves are ordered along r -> w -> b -> a -> head.
    def chain(s, raw, p, side=True):
        nodes = []
        for u in range(h+rng.randrange(4)):
            low = max(s[0], p[0] if u < raw else 0)
            nodes.append((rng.choice((low, rng.randint(low, 10*h), 10*h)), ()))
        if side:
            nodes[-1] = nodes[-1][0], ((s[0],)*h,)
        check(h, nodes, s, raw, p)
        return nodes

    iw = rng.randint(0, w[0]//10)
    R = chain(r, 0, r)
    W = chain(w, iw, r)
    B = chain(b, rng.randint(0, b[0]//10), w)
    A = chain(a, rng.randint(0, a[0]//10), b)
    old = chain(head, i+1, a, False)
    dummy = [(10*h, ())]*h
    above = [(0, ())]+dummy
    context = above+R+W+B+A
    x = tuple(max(0, w[0]-6, u) for u in (a[1]-4, a[2]-1, a[0]-1))
    y = tuple(max(0, w[0]-3, u) for u in (a[2]-5, a[0]-2, a[1]-5))
    j = x[0]
    q = max(j, w[0]-3)
    # Prune the old leaf after node i+1, keeping its first i guards.
    require(old[i][0] >= j+1)
    path = context+old[:i]
    anchor = max(u for u, (v, _) in enumerate(path) if v <= j)
    # Physically expand the leaf into 3h nested context copies around 0.
    block = [(j, path[anchor][1])] + path[anchor+1:]
    copied = block * (3*h)
    require(mass(path+copied)+1 <= (3*h+1)*mass(context+old))

    # In the last copy, cut off the entire active child below w.
    last = len(copied)-len(block)
    wstart = len(above)+len(R)
    wend = wstart+len(W)-1
    require(anchor <= wend)
    stop = last+wend-anchor
    kept = [(v, ()) for v, _ in copied[:stop]]+[copied[stop]]
    require(kept[-1][1] == W[-1][1])
    if w[0] <= j:
        hist["low"] += 1
        hist["anchor-in-W" if anchor >= wstart else "anchor-above-W"] += 1
        ycut, wcut = h*len(block), 2*h*len(block)
    elif q <= j:
        hist["high"] += 1
        ycut, wcut = h*len(block), last+wstart-anchor
    else:
        hist["expensive"] += 1
        require(anchor < len(above))
        ycut, wcut = last+len(above)-anchor, last+wstart-anchor
        require([v for v, _ in kept[ycut:wcut]] == [v for v, _ in R])

    check(h, old[:i]+kept[:ycut], x, i, a)
    check(h, kept[ycut:wcut], y, i, x)
    check(h, kept[wcut:], (w[0],)*3, iw, y)
    require(edge((w[0],)*3, w))  # side chain keeps its original reserve
    require(mass(path+kept) <= (3*h+1)*mass(context+old))

    # Separately test a zero-head repetition through this same parent A.
    # A zero trigger makes two copies of the residual innermost parent.
    # Keep one and prune the other to the next zero trigger.
    n = rng.randint(1, 8)
    root = [(10*h, ())]
    z = build(root+A, ((0, ()),))
    for _ in A[1:]:
        z = trim_last_to_zero(repeat(z, 2))
    require(repeat(z, n) == (10*h, (build(A),)*n))
    hist["repeats"] += 1


def run():
    rng = Random(359)
    hist = Counter()
    for _ in range(4000):
        sample(rng, hist)
    require(all(hist[k] for k in ("low", "high", "expensive", "anchor-in-W", "anchor-above-W")))
    print(dict(hist))


if __name__ == "__main__":
    run()
