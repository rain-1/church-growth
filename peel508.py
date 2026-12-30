"""Words compiled under an extra binder, and two stack actions. See report 508."""
from functools import cache

from negative42 import free as open_term
from symbolic import I, app, free, lam, replace

N, W, A, L, U = "numeral", "word", "map", "numeric-map", "unknown"
S, Z, J = "stack", "wrapped-number", "identity"
G, C, C2, R, INF = "clone", "one-copy", "many-copy", "square", "unsolvable"
CLONE = ((((1, 0), 0),),)


class Stop(Exception):
    pass


def search(f, budget=1600, *, compile_words=True, stacks=True):
    """A closed input, with numerical parameter n >= 4."""
    used = set()

    def tick():
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Stop

    @cache
    def run(t, e):
        tick()
        if type(t) is int:
            return e[t]
        if app(t):
            return act(run(t[0], e), run(t[1], e))
        if t == I:
            return J
        if stacks and t == CLONE:
            return G
        u = t[0]
        if not free(u):
            return "const", run(u, (U,) + e)
        if app(u) and u[1] == 0 and not free(u[0]):
            return run(u[0], (U,) + e)
        return "abs", u, tuple(v if free(t, j) else U for j, v in enumerate(e))

    def marked(t, static):
        """0 = static payload, 1 = lowered, 2 = composition. -1 declines."""
        if t == 0:
            return 2
        if not free(t):
            return 0 if static(t) else -1
        if not app(t):
            return -1
        a, b = (marked(v, static) for v in t)
        if min(a, b) < 0:
            return -1
        if b == 2:
            return 2 if not a else -1
        return 1

    def compiler(body, mark):
        if not lam(body):
            return False

        def outer(t):
            return mark(replace(t, None, 0, -1))

        def lowered(t):
            return outer(t) in (0, 1)

        def build(t):
            if marked(t, lowered) >= 0:
                return True
            if app(t):
                a, b = t
                if not free(a):
                    return outer(a) >= 0 and build(b)
                if not free(b):
                    return lowered(b) and build(a)
            return False
        return build(body[0])

    def stack(t, e):
        # T_j z = z [K z]_j or T_i z [K z]_r, with j>0.
        nonempty = False
        while app(t) and t[1] == (1,):
            nonempty = True
            t = t[0]
        if t == 0:
            return nonempty
        if app(t) and t[1] == 0 and not free(t[0]):
            v = run(t[0], (U,) + e)
            return (nonempty and v == J) or fits(v, S)
        return False

    @cache
    def fits(v, goal):
        tick()
        if goal == v:
            return True
        if goal == Z:
            while v[0] == "const":
                v = v[1]
            return v in (N, Z)
        if goal == S:
            return v[0] == "abs" and stack(v[1], v[2])
        if goal == W:
            if v in (N, J):
                return True
            if v[0] in ("const", "power"):
                return fits(v[1], W)
            if v[0] == "abs":
                _, body, e = v
                def mark(t):
                    return marked(t, lambda a: fits(run(a, (U,) + e), W))
                if mark(body) >= 0:
                    return True
                if compile_words and compiler(body, mark):
                    used.add("compiler")
                    return True
        if goal in (A, L):
            arg = W if goal == A else N
            return fits(act(v, arg), arg)
        return False

    @cache
    def act(a, b):
        tick()
        if a == J:
            return b
        if a[0] == "const":
            return a[1]
        if a == N:
            if b in (J, N, W, A, L, Z) or b[0] in ("const", "power"):
                return b
            return "power", b
        if stacks:
            if a == INF:
                return INF
            if a == G and b == N:
                return C
            if a in (R, C, C2) and b == N:
                return N
            if a == C and b == G:
                return R
            if a in (R, C2) and b == G:
                return INF
            if a == ("power", G):
                if b == N:
                    return C2
                if b == G:
                    return R
            if fits(a, S):
                if fits(b, S):
                    return S
                if fits(b, Z):
                    return Z
        if a[0] == "abs":
            return run(a[1], (b,) + a[2])
        if a == L and b == N:
            return N
        if a in (W, A):
            if fits(b, W):
                return W
            if a == W and fits(b, A):
                return A
        if a[0] == "power":
            step = a[1]
            if fits(a, W) and fits(b, A) and not fits(b, W):
                return A
            goals = (S, Z, INF, N, W, L, A) if stacks else (N, W, L, A)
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
            if v == INF:
                return "clone"
            if v in (G, C, C2, R):
                return "copies"
            if v in (S, Z):
                return "stack"
            if fits(v,W):
                return "compiler" if used else "map"
            if i < 4:
                v = act(v, N)
    except (Stop, RecursionError):
        return None
    finally:
        run.cache_clear()
        act.cache_clear()
        fits.cache_clear()


def prove(b):
    if open_term(b):
        raise ValueError("closed sources only")
    from screen37 import simplify
    return search(b) or (search(t) if (t := simplify(b)) != b else None)
