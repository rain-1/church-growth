"""Infer a height at most n + a fixed constant for hereditary words. Note 665."""
import blc
from positive import free, literal
from families import app, lam
from partial29 import display


class Unsupported(Exception):
    pass


def height(t, env, loops=True):
    """Pairs (c, flag) denote c + flag*n. None in env is the input M."""
    def join(a, b):
        return max(a[0], b[0]), a[1] or b[1]

    def up(a):
        return a[0] + 1, a[1]

    def static(u, data):
        return height(u, data, False)

    def iterate(step, seed):
        if not loops or not lam(step) or seed[1] or any(h and h[1] for h in env):
            raise Unsupported
        k = max(4, seed[0])
        c, _ = static(step[0], ((k, False),) + env)
        if c > k + 1:
            raise Unsupported
        return k, True

    if isinstance(t, int):
        return env[t] or (0, False)
    if literal(t):
        return 0, False
    if lam(t):
        inner = ((0, False),) + env

        def linear(u):
            if u == 0:
                return 0, False
            if 0 not in free(u):
                return up(height(u, inner, loops))
            if app(u):
                f, x = u
                if 0 not in free(f):
                    return join(height(f, inner, loops), linear(x))
                if 0 not in free(x):
                    return join(linear(f), up(height(x, inner, loops)))
            raise Unsupported

        return linear(t[0])

    a, b = t
    k = height(b, env, loops)
    if lam(a):
        return height(a[0], (k,) + env, loops)
    try:
        h, flag = height(a, env, loops)
    except Unsupported:
        if app(a) and isinstance(a[0], int) and env[a[0]] is None:
            return iterate(a[1], k)
        raise
    return join((max(0, h-1), flag), k)


SPECIAL = {
    "(λm.m(m(λabc.a)m(λa.a)))": "constant",
    "(λm.m(m(λabc.a)(λa.a)m))": "constant",
    "(λm.m(λab.b(λc.a))m(λa.a))": "constant",
    "(λm.m(λabc.a)mm(λa.a))": "constant",
    "(λm.m(λab.b(λc.a))(λa.a)m)": "constant",
    "(λm.m(λabc.a)m(λa.a)m)": "constant",
    "(λm.m(λabc.a)(λa.a)mm)": "constant",
    "(λma.m(λbc.m(b(λd.c))))": "map",
    "(λm.m(λab.a(λc.cb)m))": "map",
    "(λm.m(λa.m(λb.b(a(λc.a)))))": "reset",
    "(λm.m(λa.a(λbc.ca))(λa.a))": "reversal",
    "(λm.m(λab.b(λc.a(λd.d)))m)": "constant",
    "(λm.m(λab.a(λc.ab))m)": "constant",
    "(λm.m(λab.m(a(λc.b)))m)": "constant",
}


def rule(t):
    if free(t) or not lam(t):
        return
    if len(blc.encode(t)) == 30 and display(t) in SPECIAL:
        return SPECIAL[display(t)]
    env = (None,)
    u = t[0]
    while True:
        try:
            height(u, env)
            return "height"
        except Unsupported:
            if lam(u):
                env = ((0, False),) + env
                u = u[0]
                continue
            if app(u) and isinstance(u[0], int) and env[u[0]] is None and lam(u[1]):
                try:
                    c, _ = height(u[1][0], ((4, False),) + env, False)
                    if c <= 5:
                        return "unseeded"
                except Unsupported:
                    pass
            return


def classify(t):
    r = rule(t)
    if r in ("reversal", "constant"):
        return "primitive"
    if r:
        return "below-I"
