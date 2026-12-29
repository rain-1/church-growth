"""Report 424. Read back through factored closures while pricing variable levels."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys

from check_feedback49 import read
from tick_census import normalize
from verify_61 import encode, parse, require

BITS = "0100011010000110011000000111000010101111011010110"
EXPECTED = 46617016545265847588963909519052556329086759184497430511233287888036162448261255717822317145433253057743861579246416979959796762


class Cut(Exception):
    pass


def count(program, cap=25000):
    root, rules = program
    work = 0

    def charge():
        nonlocal work
        work += 1
        if work > cap:
            raise Cut

    # A neutral is (0, base cost, histogram). At depth d its actual
    # cost is base + d times the number of external variable occurrences.
    @lru_cache(maxsize=None)
    def quote(v, depth):
        charge()
        if v[0] == 0:
            return v
        x = (0, 1-depth, ((depth, 1),))
        _, base, uses = quote(call(v, x, depth+1), depth+1)
        hist = dict(uses)
        total = sum(hist.values())
        newly_bound = hist.pop(depth, 0)
        return 0, base+2+total+depth*newly_bound, tuple(hist.items())

    @lru_cache(maxsize=None)
    def call(x, y, depth):
        charge()
        if x[0] == 0:
            _, cost, uses = quote(y, depth)
            hist = Counter(dict(x[2]))
            hist.update(dict(uses))
            return 0, x[1]+cost+2, tuple(sorted(hist.items()))
        k, body = rules[x[0]]
        if len(x) < k:
            return (*x, y)
        return ev(body, (*x[1:], y), depth)

    def ev(t, env, depth):
        if type(t) == int:
            return (t,) if t < 0 else env[t]
        return call(ev(t[0], env, depth), ev(t[1], env, depth), depth)

    try:
        _, bits, remaining = quote(ev(root, (), 0), 0)
        require(not remaining and bits > 0, "root price")
        return bits, call.cache_info().misses, quote.cache_info().misses
    finally:
        call.cache_clear()
        quote.cache_clear()


def dag_count(program, cap=100000):
    """Second pricing algorithm. Retain the output tree as a shared graph."""
    root, rules = program
    nodes = []
    owner = {}

    def node(*parts):
        if len(nodes) == cap:
            raise Cut
        nodes.append(parts)
        return len(nodes)-1

    def readback(x, d):
        if type(x) == int:
            return x
        variable = node(None, None, None)
        binder = node(readback(apply(x, variable, d+1), d+1))
        owner[variable] = binder
        return binder

    def apply(x, y, d):
        if type(x) == int:
            return node(x, readback(y, d))
        arity, body = rules[x[0]]
        args = x[1:] + (y,)
        return visit(body, args, d) if len(args) == arity else x + (y,)

    def visit(t, env, d):
        if type(t) == int:
            return env[t] if t >= 0 else (t,)
        return apply(visit(t[0], env, d), visit(t[1], env, d), d)

    top = readback(visit(root, (), 0), 0)
    # Propagate both path counts and sums of path depths. An abstraction
    # edge adds one to the depth of every path that crosses it.
    paths = [0]*len(nodes)
    depths = paths.copy()
    paths[top] = 1
    bits = 0
    for i in reversed(range(len(nodes))):
        t = nodes[i]
        if len(t) == 3:
            if paths[i]:
                binder = owner[i]
                uses, remainder = divmod(paths[i], paths[binder])
                require(not remainder, "binder multiplicity")
                bits += depths[i] + paths[i] - uses*depths[binder]
        else:
            bits += 2*paths[i]
            for j in t:
                paths[j] += paths[i]
                depths[j] += depths[i] + (paths[i] if len(t) == 1 else 0)
    return bits, len(nodes)


def controls():
    import blc
    import return_bounds
    from tick_census import contexts
    tested = 0
    for n in range(4, 18):
        for t in contexts(n, 0, 0):
            p = return_bounds.hoist(blc.parse(encode(t)))
            require(count(p)[0] == dag_count(p)[0] == len(encode(normalize(t))), "small readback")
            tested += 1
    print("small controls", tested)


if __name__ == "__main__":
    sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
    import blc
    import return_bounds
    sys.setrecursionlimit(5000)
    controls()
    b = [r["blc"] for r in read("open49") if r["family"] == "wrapper49"][44]
    require(b == BITS, "wrapper 45")
    result = count(return_bounds.hoist(blc.parse(b)))
    require(result == (EXPECTED, 9446, 2065), "count")
    other, size = dag_count(return_bounds.hoist(blc.parse(b)))
    require(other == EXPECTED, "second pricing")
    print("shared output graph", size)
    print("BLC bits, application and quotation misses", result)
