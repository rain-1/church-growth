"""Protect a probe even when arbitrary arguments can be erased. Report 525."""
from functools import cache

from negative42 import free
from screen37 import simplify
from symbolic import I, app

N, J, E, S, C, B, D, G, Z, U = tuple("njescbdgzu")


class Limit(Exception):
    pass


def search(t, cutoff=1, budget=1500, *, wide=False, transfer=True):
    """E closes under application, S protects Z. B means protected and local."""
    if cutoff < 1:
        return None

    def spend():
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Limit

    @cache
    def scope(v):
        # 0 closed, 1 possibly mentions z, 2 possibly mentions younger variables.
        if v[0] == "abs":
            return max(map(scope, v[2]), default=0)
        if v[0] == "power":
            return scope(v[1])
        return 2 if v in (U, G) else int(v in (Z, D, B))

    @cache
    def read(b, env):
        spend()
        if type(b) == int:
            return env[b]
        if app(b):
            return act(read(b[0], env), read(b[1], env))
        if b == I:
            return J
        return "abs", b[0], tuple(v if i in free(b) else C for i, v in enumerate(env))

    @cache
    def fits(v, q):
        spend()
        if v == q:
            return True
        if q == N or v == U:
            return False
        if q == B:
            return scope(v) <= 1 and fits(v, G)
        if q == G:
            if not scope(v) or v == B:
                return True
            if v[0] == "power":
                return fits(v[1], G)
            return v[0] == "abs" and fits(act(v, G), G)
        if q == D:
            if scope(v) > 1:
                return False
            if v == Z or fits(v, B):
                return True
            if v[0] == "power":
                return fits(v[1], D)
            return v[0] == "abs" and fits(act(v, B), B)
        if q in (E, S) and not scope(v) and transfer:
            if v == S or (q == E and v in (N, J)):
                return True
            if v[0] == "power":
                return fits(v[1], q)
            if v[0] == "abs":
                if wide and not fits(act(v, D), D):
                    return False
                if (q == S or not wide) and not fits(act(v, Z), B):
                    return False
                return fits(act(v, E), E)
        return False

    @cache
    def act(a, b):
        spend()
        if a == J:
            return b
        if a[0] == "abs":
            return read(a[1], (b,) + a[2])
        if a == N:
            if b in (N, J) or b[0] == "power":
                return b
            return "power", b
        if a[0] == "power":
            f = a[1]
            for i in range(cutoff + 1):
                for q in (S, N, E, B, D, G):
                    if fits(b, q) and fits(act(f, q), q):
                        return q
                if i < cutoff:
                    b = act(f, b)
            return U
        if a == Z and scope(b) <= 1:
            return B
        if a in (E, S):
            if b == Z:
                return B if a == S else D
            if fits(b, E):
                return E
            if wide and fits(b, D):
                return D
        if a == D and fits(b, B):
            return B
        if fits(a, G) and fits(b, G):
            return B if max(scope(a), scope(b)) <= 1 else G
        return C if not max(scope(a), scope(b)) else U

    try:
        v = act(read(t, ()), N)
        return fits(act(v, Z), G)
    except (Limit, RecursionError):
        return None
    finally:
        read.cache_clear()
        act.cache_clear()
        fits.cache_clear()
        scope.cache_clear()


def prove(b, **opts):
    if free(b):
        raise ValueError("closed sources only")
    for t in dict.fromkeys((b, simplify(b))):
        for u in (1, 4):
            for wide in (False, True):
                if search(t, u, wide=wide, **opts):
                    return f"{'wide' if wide else 'seal'}{u}"
