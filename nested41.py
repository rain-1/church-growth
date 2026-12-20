"""Recognize nested lambda bodies by checking rows on demand. See note 118."""

from functools import cache

from demand_table import NUMS, A, B, L, Limit, N, Q, U, admits, tables
from symbolic import free, lam


def check(f, n, t, eager=False, budget=700):
    if not lam(f) or not 2 <= n <= 6:
        return
    nodes = []
    ids = {}

    def tick():
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Limit

    def run(b, env):
        if type(b) == int:
            return env[b]
        if lam(b):
            if b in NUMS:
                return make(b, ())
            key = tuple(x if free(b, i) else U for i, x in enumerate(env))
            return make(b, key)
        return apply(run(b[0], env), run(b[1], env))

    def make(b, env):
        if (b, env) not in ids:
            ids[b, env] = len(nodes) + 6
            nodes.append((b, env))
        return ids[b, env]

    @cache
    def tag(g):
        if g <= U:
            return g
        tick()
        b, env = nodes[g - 6]
        if b in NUMS:
            return N
        for d in (L, A, Q, N):
            if all(y == U or admits(tag(run(b[0], (x,) + env)), y) for x, y in enumerate(t[d])):
                return d
        return U

    @cache
    def apply(g, x):
        tick()
        if g <= U:
            return t[g][tag(x)] if g not in (B, L, U) else t[g][U]
        b, env = nodes[g - 6]
        if eager and b not in NUMS:
            d = tag(g)
            if d != U:
                return apply(d, x)
        if b in NUMS:
            if x > U and b == NUMS[0] and nodes[x - 6][0] == b:
                return make(NUMS[2], ())
            if tag(x) != U:
                return t[N][tag(x)]
        return run(b[0], (x,) + env)

    try:
        g = apply(make(f, ()), make(NUMS[n - 2], ()))
        for i in range(3):
            if g == B:
                return i
            g = apply(g, U)
    except (Limit, RecursionError):
        pass
    finally:
        tag.cache_clear()
        apply.cache_clear()


def decide(f):
    if not lam(f):
        return
    for n in range(2, 5):
        for i in (2, 3, 0, 1):
            t = tables()[i]
            for mode in (0, 1):
                if (p := check(f, n, t, mode)) is not None:
                    return n, (p, i, mode)
