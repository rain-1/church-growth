"""Projection clocks and self-application with a changing exponent. Note 526."""
from functools import cache

from negative42 import free
from screen37 import simplify
from symbolic import I, K, app, lam

N, J, P, L, H, U = "number", "identity", "K", "pure", "clock", "unknown"


class Limit(Exception):
    pass


def search(t, cutoff=1, budget=900, *, clocks=True, spines=False):
    if cutoff < 1:
        return None

    def spend():
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Limit

    @cache
    def read(b, env):
        spend()
        if type(b) == int:
            return env[b]
        if app(b):
            return act(read(b[0], env), read(b[1], env))
        if b == I:
            return J
        if b == K:
            return P
        if 0 not in free(b[0]):
            return "k", read(b[0], (U,) + env)
        a, k = b[0], 0
        while lam(a):
            k += 1
            a = a[0]
        if a == k:
            return L
        return "abs", b[0], tuple(v if i in free(b) else U for i, v in enumerate(env))

    def operator(a, i, env):
        # x or any nesting of positive powers of x. The counters may
        # depend on older parameters but may not depend on x or b.
        while app(a):
            if (any(j <= i for j in free(a[0]))
                    or read(a[0], (U,) * (i + 1) + env) != N):
                return False
            a = a[1]
        return a == i

    def clock(a, env):
        if spines:
            # One copy of x among the right arguments, at an arbitrary slot.
            consumed = False
            while app(a):
                arg = a[1]
                if operator(arg, 0, env) and not consumed:
                    consumed = True
                elif 0 in free(arg) or not fits(read(arg, (U,) + env), L):
                    return False
                a = a[0]
                if operator(a, 0, env):
                    return True
            return False
        if not app(a) or not operator(a[0], 0, env):
            return False
        while app(a) and operator(a[0], 0, env):
            a = a[1]
        if 0 not in free(a):
            return fits(read(a, (U,) + env), L)
        if operator(a, 0, env):
            return True
        if not lam(a):
            return False
        b = a[0]
        while app(b) and operator(b[0], 1, env):
            b = b[1]
        s = 0
        while lam(b):
            b = b[0]
            s += 1
        return b == s

    @cache
    def fits(v, q):
        spend()
        if v == q:
            return True
        if q == N:
            return False
        if v in (N, J, P, L):
            return True
        if v[0] in ("power", "k"):
            return fits(v[1], q)
        if v[0] != "abs":
            return False
        if spines:
            a = v[1]
            while app(a):
                if 0 in free(a[1]) or not fits(read(a[1], (U,) + v[2]), L):
                    break
                a = a[0]
            if a == 0:  # pure forwarding frame
                return True
        return q == H and clocks and clock(v[1], v[2])

    @cache
    def act(a, b):
        spend()
        if a == J:
            return b
        if a[0] == "k":
            return a[1]
        if a == N:
            if b in (N, J) or b[0] in ("power", "k"):
                return b
            return "power", b
        if a == P:
            return "k", b
        if a[0] == "abs":
            if clocks and fits(b, H) and fits(a, H):
                return H
            return read(a[1], (b,) + a[2])
        if a[0] == "power":
            f = a[1]
            for i in range(cutoff + 1):
                for q in (N, L, H):
                    if fits(b, q) and fits(act(f, q), q):
                        return q
                if i < cutoff:
                    b = act(f, b)
            return U
        if a == L and fits(b, L):
            return L
        if a in (H, L) and fits(b, H):
            return H
        return U

    try:
        v = act(read(t, ()), N)
        for i in range(4):
            if fits(v, H):
                return f"clock{cutoff}-{i}"
            if i < 3:
                v = act(v, N)
    except (Limit, RecursionError):
        return None
    finally:
        read.cache_clear()
        act.cache_clear()
        fits.cache_clear()


def prove(b, **opts):
    if free(b):
        raise ValueError("closed sources only")
    for t in dict.fromkeys((b, simplify(b))):
        for u in (1, 4):
            if answer := search(t, u, **opts):
                return answer
