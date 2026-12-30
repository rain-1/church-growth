"""Factories for word programs. Report 515."""
from functools import cache

from negative42 import free as open_term
from symbolic import I, app, free, lam, replace
from screen37 import simplify

N, W, A, S, U, P, J = "numeral", "word", "map", "suspension", "unknown", "proper", "identity"


D, T, E, L, B, Q = "S-S", "W-S", "A-A", "N-N", "W-A", "A-S"
ARROWS = {
    A: (W, W), L: (N, N), D: (S, S), B: (W, A), E: (A, A), Q: (A, S), T: (W, S),
    "NN-NN": (L, L), "N-NN": (N, L), "W-WA": (W, B), "S-A": (S, A),
    "W-SS": (W, D), "A-W": (A, W), "W-N": (W, N), "N-W": (N, W),
    "A-WA": (A, B), "W-AA": (W, E),
}
BASE_GOALS = (N, P, W, A, S)
EXTRA_GOALS = tuple(tag for tag in ARROWS if tag != A)


class Stop(Exception):
    pass


def search(f, budget=2000, *, factories=True, recursive=True, higher=True, data_only=False):
    """Check a closed source on every Church input of index at least four."""
    goals = BASE_GOALS + EXTRA_GOALS if higher else BASE_GOALS
    if data_only:
        # Report 597. Each unbounded loop carries word data, never a map.
        goals = (N, P, W)

    def tick():
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Stop

    @cache
    def run(t, e):
        tick()
        if type(t) == int:
            return e[t]
        if app(t):
            return act(run(t[0], e), run(t[1], e))
        if t == I:
            return J
        u = t[0]
        if not free(u):
            return "const", run(u, (U,) + e)
        if app(u) and u[1] == 0 and not free(u[0]):
            return run(u[0], (U,) + e)
        return "abs", u, tuple(v if free(t, j) else U for j, v in enumerate(e))

    def program(t, e):
        # Compile lambda x.t as a proper word, wrapped word, or fail.
        tick()
        if t == 0:
            return P
        if not free(t):
            return W if fits(run(t, (U,)+e), W) else None
        if lam(t) and not free(t[0]):
            return program(replace(t[0], I), e)
        if app(t):
            a, b = t
            if not free(a):
                v = run(a, (U,)+e)
                if fits(v, W) and (y:=program(b, e)):
                    return P if y == P and fits(v, P) else W
            if not free(b) and fits(run(b, (U,)+e), W):
                return program(a, e)
        if factories and lam(t):
            hole = None

            def visit(v, i):
                nonlocal hole
                if v == i:
                    return True
                if lam(v):
                    return not free(v[0]) and visit(v[0], i+1)
                if not app(v):
                    return False
                a, b = v
                env = (U,)*(i+2)+e
                if free(a, i):
                    # Right application by a static word.
                    return (not free(b, i) and not free(b, i+1) and
                            fits(run(b, env), W) and visit(a, i))
                if not free(a, i+1):
                    return fits(run(a, env), P) and visit(b, i)
                h = replace(a, None, 0,-1-i)
                if hole is None:
                    hole = h
                return hole == h and visit(b, i)

            if visit(t[0], 0) and hole is not None:
                # The emitted word contains copies of ONE computed token.
                # If that computation is constant, its composition is still
                # a word but may be wrapped, so retain the weaker grade.
                if hole == 0:
                    return P
                if recursive:
                    return program(hole, e)
        return None

    @cache
    def fits(v, goal):
        tick()
        if goal == v:
            return True
        if goal == S:
            if v[0] in ("const", "power"):
                return fits(v[1], S)
            return fits(v, W) or fits(v, A)
        if goal in (P, W):
            if v in (N, J, P):
                return True
            if v[0] == "const":
                return goal == W and fits(v[1], W)
            if v[0] == "power":
                return fits(v[1], goal)
            if v[0] == "abs":
                _, body, e = v
                return program(body, e) in (P, goal)
        if goal in ARROWS and not data_only:
            x, y = ARROWS[goal]
            return fits(act(v, x), y)
        return False

    @cache
    def act(a, b):
        tick()
        if a == J:
            return b
        if a[0] == "const":
            return a[1]
        if a[0] == "abs":
            return run(a[1], (b,)+a[2])
        if a == N:
            if b in (N, W, A, S, P, J, D, E, L) or b[0] in ("const", "power"):
                return b
            return "power", b
        if a in ARROWS:
            x, y = ARROWS[a]
            return y if fits(b, x) else U
        if a in (P, W) and fits(b, W):
            return W
        if not data_only and ((a in (P, W) and fits(b, S)) or (a == S and fits(b, W))):
            return S
        if a[0] == "power":
            step = a[1]
            for i in range(5):
                for goal in goals:
                    if fits(b, goal) and fits(act(step, goal), goal):
                        return goal
                if i < 4:
                    b = act(step, b)
        return U

    try:
        v = act(run(f, ()), N)
        for i in range(5):
            if fits(v, W if data_only else S):
                return True
            if i < 4:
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
        if search(t, **opts):
            return "factory"


if __name__ == "__main__":
    import csv
    import blc

    for n in range(38, 42):
        counts = [0] * 4
        name = f"after513-{n}" if n in (38, 41) else f"open{n}"
        with open(f"results/round507/{name}.csv") as stream:
            for row in csv.DictReader(stream):
                b = blc.parse(row["program"])
                if prove(b):
                    counts[0] += 1
                    for i, key in enumerate(("factories", "recursive", "higher"), 1):
                        counts[i] += bool(prove(b, **{key: False}))
        print(n, *counts, flush=True)
