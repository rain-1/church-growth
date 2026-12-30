"""Finite checks for report 534. No evaluation of the hydra or the hierarchy."""
from collections import Counter
from functools import lru_cache

from buchholz import diagonal, ot
from linear_paint import box, edge
from upper61 import copy, plug, repeat, unpack

H = 3
CAP = ((H, ()),)


def need(test, *args):
    if not test:
        raise AssertionError(args)


@lru_cache(maxsize=16384)
def code(t):
    """Return one principal and all threshold maxima of this physical tree."""
    i, children = t
    sub = [code(c) for c in children]
    r = tuple(sorted((p for p, _ in sub), reverse=True))
    m = [max((vis[j] for _, vis in sub), default=()) for j in range(H+1)]
    a = r if i == H else tuple(p for p in m[i] if p >= (H, r)) + ((H, r),)
    return (i, a), tuple(max(a, CAP, m[j]) if i >= j else () for j in range(H+1))


def forests(size):
    if not size:
        yield ()
        return
    for k in range(size):
        for children in forests(k):
            for rest in forests(size-k-1):
                for i in range(H+1):
                    yield ((i, children),) + rest


def check_ranks():
    counts = Counter()
    for size in range(1, 6):
        for children in forests(size-1):
            t = (0, children)
            p, vis = code(t)
            need(ot((p,)) and diagonal(1) <= (p,) < diagonal(H+1))
            counts["trees"] += 1
            path, label = unpack(t)

            def decrease(kind, u):
                q, after = code(u)
                need(ot((q,)) and q < p, kind, t, u)
                need(all(y <= x for x, y in zip(vis, after)))
                counts[kind] += 1

            for k, (i, side) in enumerate(path):
                decrease("prunings", plug(path[:k], (i, side)))
            for j in range(label):
                decrease("lowerings", plug(path, (j, ())))
            if len(path) >= (1 if label else 2):
                for k in (0, 1, 2, 4):
                    if label:
                        decrease("copies", copy(path, label-1, k))
                    else:
                        decrease("repeats", repeat(path, k))
    print(dict(counts))


def demands(s):
    """Possible effective charges when the raw label is not specified."""
    return {s[0]} | {v for v in range(s[0]+1, s[1]+1) if v >= 7 and v % 4 == 3}


def local():
    # Keep one representative for each distinct (w0,e(w),b,e(b),a,e(a),i).
    triples = [(r, r+u, r+v) for r in range(25) for u in range(4) for v in range(u+1)]
    predecessors = {s: [p for p in triples if edge(p, s)] for s in triples}
    roots = {b: {(w[0], e) for w in predecessors[b] for e in demands(w)} for b in triples}
    cases = needed = raised = 0
    for a in triples:
        for i in range(a[0]//4):
            # Head charge 4*(i+1)+3 must fit beneath a[0]+3.
            for ea in demands(a):
                for b in predecessors[a]:
                    for eb in demands(b):
                        for w, ew in roots[b]:
                            if ew > a[0]+5:
                                continue
                            x = tuple(max(0, ew-6, eb-5, u) for u in (a[1]-4, a[2]-1, a[0]-1))
                            floor = 4*i+3 if i else 0
                            y = tuple(max(v, ew-3, ea-5, u) for u,v in
                                      zip((a[2]-5, a[0]-2, a[1]-5), (max(0,floor-3),floor,max(0,floor-3))))
                            r = max(w, floor-4)
                            z = r, max(r, ew), r
                            ex, ey = max(x[0], floor), max(y[0], floor)
                            need(box(x) and box(y) and box(z) and ex <= x[1] and ey <= y[1])
                            need(edge(a, x) and edge(x, y) and edge(y, z))
                            need(x[0] < min(a[0], b[0]) and y[0] <= max(x[0], ew-3))
                            need(eb <= x[0]+5 and ea <= y[0]+5 and ex <= r+5)
                            if r > w:
                                raised += 1
                                need(r == w+1 and r <= x[0] and b[0] >= w+3)
                                need(r <= b[0]-4+5)
                            if ey > max(0, w-4)+5:
                                needed += 1
                                need(b[0] >= w and ey <= b[0]+5)
                            cases += 1
    print(cases, "local repairs,", needed, "use the earlier sibling bound,", raised, "raise the copied root")
    for scale in range(1, 8):
        i = 9
        q = scale*(i+1)
        w, b, a, head = [(v,)*3 for v in (q-9, q-6, q-3, q)]
        need(edge(w, b) and edge(b, a) and edge(a, head))
        need(w[2]+1 < scale*i)
    print("Flat-copy obstruction at each scale from 1 to 7")


if __name__ == "__main__":
    local()
    check_ranks()
