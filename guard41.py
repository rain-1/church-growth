"""Cyclic application proofs with bounded observations. See note 122."""

from functools import cache

from arithmetic import Z
from demand_table import NUMS
from symbolic import I, app, free, lam


class Outside(Exception):
    pass


def check(f, n, cap=6, mod=2, delay=0, budget=1500, trace=None):
    if not lam(f) or n < 0 or cap < 4 or mod not in (2, 6, 12) or delay not in (0, 1, 2):
        return
    nodes = []
    ids = {}
    active = set()
    cuts = set()

    def make(*key):
        if key not in ids:
            ids[key] = len(nodes)
            nodes.append(key)
        return ids[key]

    def pack(k):
        return k if k < cap else cap + (k - cap) % mod

    def numeral(k):
        return make("n", pack(k))

    def power(g, k):
        a, *v = nodes[g]
        if a in ("i", "c"):
            return g
        if a == "h" and v[0] <= 1:
            return make("h", 1)
        if a == "n":
            b = v[0]
            if b < 2 or k < cap.bit_length() and b**k < cap:
                return numeral(b**k)
            return numeral(cap + (pow(b, k, mod) - cap) % mod)
        if a == "p":
            return power(v[0], pack(v[1] * k))
        return make("p", g, k)

    def run(t, env):
        if type(t) == int:
            return env[t]
        if app(t):
            return act(run(t[0], env), run(t[1], env))
        if t == I:
            return make("i")
        if t == Z:
            return numeral(0)
        if t in NUMS:
            return numeral(2 + NUMS.index(t))
        if not free(t[0]):
            return make("c", run(t[0], (None,) + env))
        return make("l", t[0], tuple(v if free(t, i) else None for i, v in enumerate(env)))

    def act(g, x):
        key = g, x
        if key in active:
            cuts.add(key)
            return make("h", delay)
        return memo(g, x)

    @cache
    def memo(g, x):
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Outside
        key = g, x
        active.add(key)
        z = step(g, x)
        active.remove(key)
        if key in cuts:
            if trace is not None:
                trace.append((key, z, list(nodes)))
            if nodes[z][0] != "h" or nodes[z][1] > delay:
                raise Outside
        return z

    def step(g, x):
        a, *v = nodes[g]
        if a == "h":
            return make("h", max(0, v[0] - 1))
        if a == "i":
            return x
        if a == "c":
            return v[0]
        if a == "l":
            return run(v[0], (x,) + v[1])
        if a == "n":
            if not v[0]:
                return make("i")
            return power(x, v[0])
        base, k = v
        seen = {}
        for i in range(cap + mod + 1):
            if k < cap and i == k:
                return x
            if x in seen:
                j = seen[x]
                p = i - j
                if k < cap or j <= cap and mod % p == 0:
                    return list(seen)[j + (k - j) % p]
                raise Outside
            seen[x] = i
            x = act(base, x)
        raise Outside

    try:
        g = run(f[0], (numeral(n),))
        for probes in range(3):
            if nodes[g] == ("h", 0):
                return probes, len(cuts)
            g = act(g, make("i"))
    except (Outside, RecursionError):
        pass
    finally:
        memo.cache_clear()


def decide(f):
    for n in (0, 1, 2, 3, 4, 5):
        for delay in (0, 1, 2):
            if r := check(f, n, 6, 2, delay):
                p, c = r
                return n, (p, c, 6, 2, delay)
