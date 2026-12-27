"""Map loops with independent primitive recursive clocks. Report 300."""
from functools import cache

import feedback_ladder
from blocks_bound import named
from symbolic import I, app, free, lam, replace

E, F = 'data', 'map'
DOUBLE = named(r'\a.a a')
REV_STEP = named(r'\m\a.a m (\b\c.c b)')[0]
REV_ARG = named(r'\m\a\b.a m (\c.c b)')[0]


def tree(t):
    return t == 0 or app(t) and tree(t[0]) and tree(t[1])


def iteration(t):
    """Peel nonempty products of counts given by application trees of m."""
    if not app(t) or not tree(t[0]):
        return
    while app(t) and tree(t[0]):
        t = t[1]
    if lam(t):
        return t


@cache
def kind(t, env):
    """No map update loops inside a step or its seed."""
    if type(t) == int:
        return env[t]
    if t == I:
        return E
    if lam(t):
        if kind(t[0], (E,) + env) == E:
            return F if free(t[0]) else E
        return None
    return product(kind(t[0], env), kind(t[1], env))


def product(a, b):
    if b == E and a in (E, F):
        return E
    if a == E and b == F:
        return F


def guarded(t):
    # Every update loop must be outside any binder except the input.
    if app(t):
        if step := iteration(t[0]):
            if kind(step[0], (F, E)) and kind(t[1], (E,)):
                return F
        return product(guarded(t[0]), guarded(t[1]))
    return kind(t, (E,))


def reversal(body):
    if app(body):
        step = iteration(body[0])
        if step == REV_STEP and body[1] in (0, I):
            return 'reversal-data'
        if step == REV_ARG and body[1] == 0:
            return 'reversal-probe'


def prove(f):
    """Upper bound by some F_(omega+c) on successful answers."""
    if feedback_ladder.recognize(f, partial=True):
        return 'feedback'
    # Expose one complete update in (lambda x.x x) T applied to m.
    if app(f) and f[0] == DOUBLE and lam(f[1]):
        f = replace(f[1][0], f[1])
    if not lam(f):
        return None
    try:
        if guarded(f[0]):
            return 'clock'
        return reversal(f[0])
    except RecursionError:
        return None
    finally:
        kind.cache_clear()
