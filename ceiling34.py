"""Conditional record bounds by words with weightless constant wrappers.

See report 294. A positive result bounds the numerical record, without
certifying which inputs actually have a full normal form.
"""
from functools import cache

from blocks_bound import named
from symbolic import app, free, lam, I


class Limit(Exception):
    pass


def words(f, fuel=3000):
    """Check that the result, possibly after probes, belongs to W."""
    N, W, U = 'N', 'W', '?'

    def tick():
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise Limit

    @cache
    def run(t, e):
        tick()
        if type(t) == int:
            return e[t]
        if app(t):
            return act(run(t[0], e), run(t[1], e))
        return 'lambda', t[0], tuple(x if free(t, j) else U for j, x in enumerate(e))

    def path(t, e, i=0):
        """One hole i, static applications on either side, unused binders."""
        if t == i:
            return True
        if lam(t):
            return not free(t[0]) and path(t[0], (U,) + e, i+1)
        if app(t):
            for u, v in (t, t[::-1]):
                if not free(u, i) and path(v, e, i) and fits(run(u, e)):
                    return True
        return False

    @cache
    def fits(v):
        tick()
        if v in (N, W):
            return True
        if v == U:
            return False
        if v[0] == 'repeat':
            return fits(v[1])
        _, t, e = v
        if not free(t):
            return fits(run(t, (U,) + e))
        if path(t, (U,) + e):
            return True
        # The composition letter b -> b o v for a static word v.
        if lam(t) and app(t[0]) and t[0][0] == 1 and not free(t[0][1], 1):
            return path(t[0][1], (U, U) + e)
        return False

    @cache
    def act(a, b):
        tick()
        if a == N and b == N:
            return N
        if fits(a) and fits(b):
            return W
        if a == N:
            return 'repeat', b
        if a[0] == 'lambda':
            return run(a[1], (b,) + a[2])
        if a[0] == 'repeat':
            step = a[1]
            for i in range(3):
                if fits(b) and fits(act(step, W)):
                    return W
                if i < 2:
                    b = act(step, b)
        return U

    try:
        v = act(run(f, ()), N)
        for i in range(4):
            if fits(v):
                return True
            if i < 3:
                v = act(v, N)
    except (Limit, RecursionError):
        return False
    finally:
        run.cache_clear()
        fits.cache_clear()
        act.cache_clear()
    return False


S = named(r'\a.a (\b.a (\c.b))')
D = named(r'\a.a a')
FEED = named(r'\a.a (\b.b (\c.b (\d.c)))')
STACK = named(r'\a.a (\b.a b (\c.b))')
REVERSE_FEED = named(r'\a.a (a (\b\c.c b))')
REVERSE = named(r'\a.a (\b\c.c b)')
FIXED = {
    named(r'\a\b.b (a b)'): 'right',
    named(r'\a\b.a (b b)'): 'square',
    named(r'\a\b.a b b'): 'copy',
}


def _clock(t, m=0):
    return t == m or app(t) and _clock(t[0], m) and _clock(t[1], m)


def _special(t):
    if not lam(t) or not app(t[0]):
        return
    op, x = t[0]
    if op == D and app(x) and _clock(x[0]) and x[1] == S:
        return 'triangular-square'
    if app(op) and _clock(op[0]):
        if op[1] == S and x == D:
            return 'triangular-start'
        if op[1] == FEED and _clock(x):
            return 'triangular-feed'
        if op[1] == STACK and x == I:
            return 'stack'
        if op[1] == REVERSE_FEED and lam(x) and _clock(x[0], 1):
            return 'reversal-feed'
    if (lam(x) and _clock(x[0], 1) and app(op) and app(op[0])
            and _clock(op[0][0]) and op[0][1] == REVERSE and _clock(op[1])):
        return 'reversal'
    if (lam(x) and _clock(x[0], 1) and app(op) and app(op[0])
            and _clock(op[0][0]) and op[0][1] in FIXED
            and (op[1] == I or _clock(op[1]))):
        return 'constant-' + FIXED[op[0][1]]


def prove(t):
    """Return a proof label from report 294, or None."""
    if words(t):
        return 'wrapped-words'
    return _special(t)
