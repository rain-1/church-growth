"""Finite arrow invariants for Church iteration."""

from functools import cache

from symbolic import D, I, K, app, free, lam

N, ID, BUILD, DUP, TOP = "N", "I", "K", "D", "?"


def const(x):
    return ("c", x)


def end(x):
    return ("e", x)


P = end(N)
T = end(P)
Z = const(ID)
CN = const(N)


class Outside(Exception):
    pass


R = "R"
W = "W"


def letter(t, env):
    """λa b. composition of a and numerals on b, or a applied to η(b)."""
    if not lam(t[0]):
        return False
    b = t[0][0]
    if b == (1, ((1, 0),)):
        return True
    seen = False
    while app(b):
        h, b = b
        if h == 1:
            seen = True
        elif type(h) != int or h < 2 or env[h - 2] != N:
            return False
    return seen and b == 0


def bounded(v):
    stack = [v]
    for _ in range(160):
        if not stack:
            return True
        t = stack.pop()
        if type(t) == tuple:
            stack.extend(t)
    return False


def prove(f, minimum=2, parity=None, right=False, limit=1500, words=False, *, max_order=3):
    """Limit endomorphism invariants to P (1), T (2), or end(T) (3)."""
    if max_order not in (1, 2, 3):
        raise ValueError("max_order must be 1, 2 or 3")
    arrows = (P, T, end(T))[:max_order]
    fuel = limit

    def tick():
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise Outside

    def run(t, env):
        if type(t) == int:
            return env[t]
        if t == I:
            return ID
        if t == K:
            return BUILD
        if t == D:
            return DUP
        if app(t):
            return act(run(t[0], env), run(t[1], env))
        if words and letter(t, env):
            return W
        if not free(t[0]):
            return const(run(t[0], (TOP,) + env))
        return ("l", t[0], tuple(v if free(t, i) else TOP for i, v in enumerate(env)))

    def mark(t, env):
        if type(t) == int:
            if t == 0:
                return 1
            return 0 if fits(env[t - 1], R) else -1
        if t == I:
            return 0
        if not app(t):
            return -1
        a, b = (mark(v, env) for v in t)
        return b if min(a, b) >= 0 and a + b < 2 else -1

    @cache
    def fits(x, d):
        tick()
        if d == TOP or x == d:
            return True
        if words and d == W:
            return x in (N, ID)
        if words and d == Z and x[0] == "l":
            return act(x, TOP) == ID
        if d == R:
            if x in (N, ID):
                return True
            if x[0] == "p":
                return fits(x[1], R)
            return x[0] == "l" and mark(x[1], x[2]) == 1
        if d[0] == "e":
            if x in (N, ID):
                return True
            return fits(act(x, d[1]), d[1])
        if d[0] == "c" and x[0] == "c":
            return fits(x[1], d[1])
        return False

    def act(g, x):
        if not bounded((g, x)):
            raise Outside
        return apply(g, x)

    @cache
    def apply(g, x):
        tick()
        if g == ID:
            return x
        if g == BUILD:
            return const(x)
        if g == DUP:
            return act(x, x)
        if words and g == W:
            if x in (N, Z):
                return x
            return W if fits(x, W) else TOP
        if words and g == N and x == W:
            return W
        if right and fits(g, R):
            if x in (N, ID, Z):
                return x
            if x == R:
                return R
            if g == R and fits(x, R):
                return R
        if g == N:
            if x in (N, ID) or x[0] == "c":
                return x
            if x[0] in ("p", "e"):
                return x
            return ("p", x)
        if g[0] == "c":
            return g[1]
        if g[0] == "e":
            return g[1] if fits(x, g[1]) else TOP
        if g[0] == "l":
            return run(g[1], (x,) + g[2])
        if g[0] == "p":
            y = g[1]
            for i in range(minimum + 1):
                for d in (x, N, ID, CN, Z, R, *arrows, W):
                    if d == W and not words:
                        continue
                    if d == R and not right:
                        continue
                    if d not in (N, ID, BUILD, DUP, R, W) and d[0] not in ("e", "c"):
                        continue
                    if d[0] == "c" and d[1] not in (N, ID):
                        continue
                    if fits(x, d):
                        a = act(y, d)
                        if fits(a, d):
                            return d
                        if parity is not None and i % 2 == parity and fits(act(y, a), d):
                            return d
                x = act(y, x)
            return TOP
        return TOP

    try:
        if lam(f):
            return run(f[0], (N,)) in (N, Z)
    except (Outside, RecursionError):
        return False
    finally:
        fits.cache_clear()
        apply.cache_clear()


def decide(f):
    for right in [False, True]:
        if prove(f, right=right):
            return (2, 0, int(right))
        if prove(f, 2, 0, right) and prove(f, 2, 1, right):
            return (2, 1, int(right))
