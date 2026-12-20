"""Finite application tables for immediate and delayed divergence. Note 106."""

from functools import cache
from itertools import product

import atlas
from symbolic import lam, replace

B, L, N, A, Q, U = range(6)
# B has no WHNF, L has no WHNF after one argument, U is unconstrained.
# Q describes two or more applications of the function class A.


@cache
def tables(wide=False):
    return list(generate(wide))


def generate(wide):
    for row in product((B, L, N, A, Q, U), repeat=5):
        if not wide and (
            row[:3] not in ((B, B, N), (L, L, N)) or row[3] != row[4] or row[3] not in (B, L)
        ):
            continue
        row = (*row, U)
        square = tuple(row[x] for x in row)
        if any(row[x] != x for x in square):
            continue
        if B not in row and L not in row:
            continue
        yield ((B,) * 6, (B,) * 6, (L, L, N, Q, Q, U), row, square, (U,) * 6)


def admits(actual, wanted):
    return actual == wanted or wanted == U or actual == B


NUMS = tuple(atlas.numeral(i) for i in range(2, 7))


class Limit(Exception):
    pass


def check(t, table):
    fuel = 220

    def tag(g):
        if type(g) == int:
            return g
        if g[0] in NUMS:
            return N
        return U

    def run(t, env):
        if type(t) == int:
            return env[t]
        if lam(t):
            if t not in NUMS:
                inputs = tuple(map(tag, env))
                if fits(t, inputs, table):
                    return A
            return t, env
        return apply(run(t[0], env), run(t[1], env))

    def apply(g, x):
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise Limit
        if type(g) == int:
            return table[g][tag(x)]
        t, env = g
        if t == NUMS[0] and type(x) != int and x[0] == t:
            return NUMS[2], ()
        if t in NUMS and tag(x) != U:
            return table[N][tag(x)]
        return run(t[0], (x,) + env)

    try:
        g = run(t, ())
        if g == B:
            return 0
        if apply(g, U) == B:
            return 1
        if apply(apply(g, U), U) == B:
            return 2
    except (Limit, RecursionError):
        pass


@cache
def fits(t, inputs, table):
    def calc(b, x):
        if type(b) == int:
            return x if b == 0 else inputs[b - 1]
        if b in NUMS:
            return N
        if lam(b):
            return U
        return table[calc(b[0], x)][calc(b[1], x)]

    return all(y == U or admits(calc(t[0], x), y) for x, y in enumerate(table[A]))


def decide(f, n, wide=False):
    t = (f, atlas.numeral(n))
    if lam(f):
        t = replace(f[0], t[1])
    try:
        for table in tables(wide):
            d = check(t, table)
            if d is not None:
                return d, *table[A][:5]
    finally:
        fits.cache_clear()
