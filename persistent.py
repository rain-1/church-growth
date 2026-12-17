"""Check a substitution invariant for full divergence. See report 20."""
from functools import lru_cache
from positive import literal

P, D, B, N = 1, 3, 4, 8  # D includes P. B denotes an unused binder around P.


def infer(term, env=(), wrapped=False):
    @lru_cache(None)
    def visit(t, ctx):
        if type(t) == int:
            return ctx[t]
        if literal(t):
            return N
        if len(t) == 1:
            body = t[0]
            if visit(body, (0,) + ctx) == D:
                return D
            if visit(body, (P,) + ctx) == D:
                if not wrapped or visit(body, (B,) + ctx) & P:
                    return P
            if wrapped and visit(body, (0,) + ctx) & P:
                return B
            return 0
        a, b = t
        x, y = visit(a, ctx), visit(b, ctx)
        if x == D or (x & P and y & P):
            return D
        if x == B or (x & P and y == B):
            return P
        if x == N and y in (N, P, D):
            return y
        # A direct substitution is also a proof for a redex.
        if type(a) == tuple and len(a) == 1:
            return visit(a[0], (y,) + ctx)
        return 0

    return visit(term, env)


def certificate(t, env=()):
    for mode in (False, True):
        if infer(t, env, mode) == D:
            return "wrapped-persistence" if mode else "persistence"


def trajectory(body):
    """A positive-input step moves N to P, P to D and preserves D."""
    return (infer(body, (N, N)) & P
            and all(infer(body, (tag, N)) == D for tag in (P, D)))
