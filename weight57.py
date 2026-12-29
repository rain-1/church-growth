"""Report 476. Exact unshared normal-form lengths by reverse occurrence counts."""
import csv
from functools import lru_cache
import sys

from second57 import Cutoff, rows
from verify_61 import closed, encode, parse, require


def score(t, cap=5000, weights=200000):
    """Return (syntax nodes, BLC bits), or None if either budget runs out."""
    require(closed(t), "open input")
    first = len(encode(t)) + 1
    nodes = [None] * first
    # In the weight tree zero means empty, -m is a multiplicity m at a leaf.
    # A binder has the body on the left and nothing on the right.
    branches = [(0, 0)]
    totals = [0]

    def memo(fn):
        return lru_cache(None)(fn)

    @memo
    def node(f, a=-1):
        if len(nodes) > 7*cap:
            raise Cutoff
        nodes.append((f, a))
        return len(nodes)-1

    def pack(v):
        return v if isinstance(v, int) else node(*map(pack, v))

    @memo
    def sub(v, a, d=1):
        if v < first:
            require(v <= d, "open closure")
            return a if v == d else v
        f, z = nodes[v]
        if z == -1:
            return node(sub(f, a, d+1))
        return node(sub(f, a, d), sub(z, a, d))

    def total(w):
        return -w if w < 0 else totals[w]

    @memo
    def pair(u, v):
        if not (u or v):
            return 0
        if len(branches) > weights:
            raise Cutoff
        branches.append((u, v))
        totals.append(total(u)+total(v))
        return len(branches)-1

    @memo
    def add(u, v):
        if not u or not v:
            return u or v
        if u < 0:
            require(v < 0, "weight alignment")
            return u+v
        require(v > 0, "weight alignment")
        a, b = branches[u]
        c, d = branches[v]
        return pair(add(a, c), add(b, d))

    @memo
    def pull(v, w, d=1):
        # Split the output weights of sub(v, a, d) between v and a.
        # The argument itself is unnecessary. Its copies are aligned by position.
        if not w:
            return 0, 0
        if v < first:
            if v == d:
                return 0, w
            require(v == 0 and w < 0, "only rigid variables carry weight")
            return w, 0
        require(w > 0, "branch")
        f, z = nodes[v]
        left, right = branches[w]
        if z == -1:
            a, b = pull(f, left, d+1)
            require(not right, "binder")
            return pair(a, 0), b
        a, b = pull(f, left, d)
        c, e = pull(z, right, d)
        return pair(a, c), add(b, e)

    calls = 0

    @memo
    def profile(v):
        nonlocal calls
        calls += 1
        if calls > cap:
            raise Cutoff
        stack, trace = [], []
        for _ in range(cap):
            if v == 0:
                n, bits, w = 1, 2, -1
                pending = []
                for z in stack:
                    child, cost, arg = profile(z)
                    pending.append(arg)
                    n += 1+child
                    bits += 2+cost
                break
            f, z = nodes[v]
            if z != -1:
                trace.append(None)
                stack.append(z)
                v = f
            elif stack:
                trace.append(f)
                v = sub(f, stack.pop())
            else:
                child, cost, w = profile(sub(f, 0))
                old, fresh = pull(f, w)
                require(fresh <= 0, "binder weights")
                n, bits, w = child+1, 2+cost+total(old), pair(old, 0)
                pending = []
                break
        else:
            raise Cutoff
        for f in reversed(trace):
            if f is None:
                w = pair(w, pending.pop())
            else:
                old, arg = pull(f, w)
                w = pair(old, 0)
                pending.append(arg)
        require(not pending, "unbalanced readback")
        return n, bits, w

    try:
        n, b, w = profile(pack(t))
        require(not w, "free variable")
        return n, b
    except (Cutoff, RecursionError):
        return None
    finally:
        for fn in (node, sub, pair, add, pull, profile):
            fn.cache_clear()


def main():
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    out.writerow(["row", "bits", "rule", "nodes", "nf_bits"])
    for i, row in enumerate(rows(), 1):
        p = score(parse(row["source"]))
        if p is not None:
            out.writerow([i, row["bits"], row["rule"], *p])


if __name__ == "__main__":
    sys.setrecursionlimit(4000)
    main()
