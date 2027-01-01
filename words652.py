"""Primitive recursive readout for words with unbounded guarded right applications.

See report 652. A nonnegative d denotes W_d. G, N, I refine W_0.
A failed judgment carries no information about normalization or size.
"""
from functools import lru_cache

from families import app, lam
from positive import free, literal

G, N, I = "guarded", "numeral", "identity"


def depth(a):
    return a if type(a) is int else 0


def compose(a, b):
    if a == I or b == I:
        return b if a == I else a
    d = max(depth(a), depth(b))
    if d:
        return d
    if G in (a, b):
        return G
    return N if a == b == N else 0


def act(a, b):
    if a in (I, N):
        return b
    if a == G and depth(b) == 0:
        return G
    return max(0, depth(a) - 1, depth(b))


class Unknown(Exception):
    pass


@lru_cache(maxsize=16384)
def infer(t, env):
    if type(t) is int:
        return env[t]
    if literal(t):
        return N
    if lam(t):
        return path(t[0], (G,) + env)
    f, x = t
    v = infer(x, env)
    if lam(f):
        return infer(f[0], (v,) + env)
    if app(f) and lam(f[1]):
        try:
            if infer(f[0], env) == N:
                # The concrete count is positive. Prove an invariant from lap 1.
                y = infer(f[1][0], (v,) + env)
                for tag in dict.fromkeys((y, *range(depth(y), 5))):
                    z = infer(f[1][0], (tag,) + env)
                    if z == tag or (type(tag) is int and depth(z) <= tag):
                        return tag
        except Unknown:
            pass
    return act(infer(f, env), v)


def path(t, env):
    if t == 0:
        return I
    if 0 not in free(t):
        return 1 + depth(infer(t, env))  # constant letter
    if app(t):
        a, b = t
        if 0 not in free(a):
            return compose(infer(a, env), path(b, env))
        if 0 not in free(b):
            tag = infer(b, env)
            return compose(G if tag == G else 1 + depth(tag), path(a, env))
    raise Unknown


def prove(t):
    if free(t) or not lam(t):
        return
    body, env = t[0], (N,)
    while True:
        try:
            return infer(body, env)
        except Unknown:
            if lam(body):
                body, env = body[0], (G,) + env
            elif app(body):
                try:
                    return infer((body, len(env)), env + (G,))
                except Unknown:
                    return
            else:
                return
