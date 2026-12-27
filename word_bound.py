"""Closure of hereditary instruction words and first-order iterations. Note 169."""
from functools import cache

from symbolic import app, free, I


class Outside(Exception):
    pass


N, W = "numeral", "word"
AW, AN = "word-map", "num-map"


def prove(term, budget=1600):
    """Bound the whole normal form on n>=2. No literal output claim."""
    return _prove(term, budget, False)


def conditional(term, budget=2400):
    """Fixed-row bound on numerical answers only. See report 265."""
    return _prove(term, budget, True)


def _prove(term, budget, marked):
    peel = 2  # Each abstract power guarantees at least two steps.

    def tick():
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Outside

    def run(t, env):
        tick()
        if type(t) == int:
            return env[t]
        if app(t):
            return act(run(t[0], env), run(t[1], env))
        if t == I:
            return "id"
        if not free(t[0]):
            return "const", run(t[0], (None,) + env)
        body = t[0]
        if app(body) and body[1] == 0 and not free(body[0]):
            # Every semantic tag denotes a term with an abstraction at the head.
            return run(body[0], (None,) + env)
        return "abs", body, tuple(x if free(t, j) else None for j, x in enumerate(env))

    def line(t, env):
        """One hole on an application path. All side branches are words."""
        if t == 0:
            return True
        if not app(t):
            return False
        for a, b in (t, t[::-1]):
            if not free(b) and fits(run(b, (None,) + env), W) and line(a, env):
                return True
        return False

    def mark(t, env):
        # A static expression may contain any previously certified block.
        # Mark 2 at the root is a composition of static operators.
        if t == 0:
            return 2
        if not free(t):
            if fits(run(t, (None,) + env), W):
                return 0
            raise Outside
        if not app(t):
            raise Outside
        left, right = (mark(u, env) for u in t)
        if right == 2:
            if left:
                raise Outside
            return 2
        return 1

    @cache
    def fits(v, target):
        tick()
        if v == target:
            return True
        if target == W:
            if v in (N, "id"):
                return True
            if v[0] in ("const", "power"):
                return fits(v[1], W)
            if v[0] == "abs":
                if marked:
                    try:
                        return mark(v[1], v[2]) in (1, 2)
                    except Outside:
                        return False
                return line(v[1], v[2])
        if target in (AW, AN):
            base = W if target == AW else N
            return fits(act(v, base), base)
        return False

    @cache
    def act(a, b):
        tick()
        if a == "id":
            return b
        if a[0] == "const":
            return a[1]
        if a[0] == "abs":
            return run(a[1], (b,) + a[2])
        if a == W or a == AW:
            if fits(b, W):
                return W
            if a == W and fits(b, AW):
                return AW
        elif a == AN and b == N:
            return N
        elif a == N:
            if b in ("id", N, AN, AW) or b[0] in ("const", "power"):
                return b
            return "power", b
        elif a[0] == "power":
            op = a[1]
            for i in range(peel + 1):
                for tag in (N, W, AN, AW):
                    try:
                        if fits(b, tag) and fits(act(op, tag), tag):
                            return tag
                    except (Outside, RecursionError):
                        continue
                if i < peel:
                    b = act(op, b)
        raise Outside

    try:
        out = act(run(term, ()), N)
        if not marked:
            return fits(out, W)
        # If out is C_k, k>=2, this probe gives C_(n^k).
        for _ in range(2):
            if fits(out, W):
                return True
            out = act(out, N)
        return fits(out, W)
    except (Outside, RecursionError):
        return False
    finally:
        act.cache_clear()
        fits.cache_clear()
