"""Application of finite towers of maps over the pure frame algebra. Note 519."""
from functools import cache
from negative42 import free as open_term
from symbolic import app, I, free
from screen37 import simplify

R = (((0, 1),),)
H, N, J, V, B, U = "pure", "number", "identity", "reverse", "wrapped", "unknown"
Z = "wheel"


class Stop(Exception):
    pass


def search(t, levels=2, budget=1400, wrap=True, wheel=True, prefer=False):
    # D_i contains data and endomorphisms of D_{i-1}.
    def level(i):
        return ("d", i) if i else H

    goals = (N,) + tuple(level(i) for i in range(levels + 1)) + ((Z,) if wheel else ())

    if prefer and wheel:
        goals = (N, H, Z, *goals[2:-1])

    def spend():
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Stop

    @cache
    def run(u, env):
        spend()
        if type(u) == int:
            return env[u]
        if app(u):
            return act(run(u[0], env), run(u[1], env))
        if u == R:
            return V
        if u == I:
            return J
        if not free(u[0]):
            return "k", run(u[0], (U,) + env)
        e = tuple(v if free(u, j) else U for j, v in enumerate(env))
        return "abs", u[0], e

    @cache
    def fits(v, q):
        spend()
        if v == q:
            return True
        if q == N or v == U:
            return False
        if v in (N, H, B, J):
            return True
        if v[0] == "power" and fits(v[1], q):
            return True
        if q == Z:
            while v[0] == "frame":
                v = v[1]
            return v == V or fits(v, H)
        if q == H:
            if v[0] == "k":
                return fits(v[1], H)
            if v[0] == "abs":
                a, env = v[1:]
                while app(a):
                    if free(a[1]) or not fits(run(a[1], (U,) + env), H):
                        return False
                    a = a[0]
                return a == 0
            return False
        lower = level(q[1] - 1)
        return fits(v, lower) or fits(act(v, lower), lower)

    @cache
    def act(a, b):
        spend()
        if a == U:
            return U
        if a == J:
            return b
        if a[0] == "k":
            return a[1]
        if a[0] == "abs":
            return run(a[1], (b,) + a[2])
        if a == V:
            if wrap and fits(b, H):
                return B
            return "frame", b
        if a == B:
            return B if b == V else act(b, H)
        if a[0] == "frame":
            return act(b, a[1])
        if a == N:
            if b in goals or b in (B, J) or b[0] in ("k", "power"):
                return b if b != B else H
            return "power", b
        if a == Z and b in (V, N):
            return Z
        if a == H:
            for q in goals[1:]:
                if (q != Z or b == V) and fits(b, q):
                    return q
        if a[0] == "d" and fits(b, H):
            return level(a[1] - 1)
        if a[0] == "power":
            f = a[1]
            if wrap and f == V and fits(b, H):
                return B
            for i in range(5):
                for q in goals:
                    if fits(b, q) and fits(act(f, q), q):
                        return q
                if i < 4:
                    b = act(f, b)
        return U

    try:
        v = act(run(t, ()), N)
        for i in range(4):
            for j in range(levels + 1):
                if fits(v, level(j)):
                    return f"map{j}-{i}"
            if wheel and fits(v, Z):
                return f"wheel-{i}"
            if i < 3:
                v = act(v, N)
    except (Stop, RecursionError):
        return None
    finally:
        run.cache_clear()
        act.cache_clear()
        fits.cache_clear()


def prove(b, **opts):
    if open_term(b):
        raise ValueError("closed sources only")
    for t in dict.fromkeys((b, simplify(b))):
        if label := search(t, **opts):
            return label
        if opts.get("wheel", True) and "prefer" not in opts:
            if label := search(t, prefer=True, **opts):
                return "first-" + label
