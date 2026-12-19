"""Divergence from recursively defined argument demands. See note 100."""

from functools import cache

import atlas
from symbolic import app, free


class Limit(Exception):
    pass


def forces(f, n, budget=15000, mode=1, probe=0):
    """Prove weak-head divergence of F C_n, optionally with three probe arguments."""
    unknown, bottom, hungry = 0, 1, 2
    nodes = [None] * 3
    table = {}
    active = set()
    assumptions = set()
    proving = set()

    def make(body, env):
        key = body, env
        if key not in table:
            table[key] = len(nodes)
            nodes.append(key)
        return table[key]

    def run(t, env):
        if type(t) == int:
            return env[t]
        if app(t):
            op = run(t[0], env)
            if op in (unknown, bottom):
                return op
            return act(op, run(t[1], env))
        return make(t[0], tuple(v if free(t, i) else unknown for i, v in enumerate(env)))

    @cache
    def test(g):
        if g in (bottom, hungry):
            return True
        if g == unknown or g in proving:
            return False
        proving.add(g)
        try:
            return act(g, hungry) == bottom
        finally:
            proving.remove(g)

    @cache
    def act(g, x):
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Limit
        if g in (unknown, bottom):
            return g
        if g == hungry:
            return bottom if test(x) else unknown
        if (g, x) in active:
            if mode == 1:
                return unknown
            assumptions.add((g, x))
            return bottom
        active.add((g, x))
        try:
            if mode and x != hungry and test(g) and test(x):
                return bottom
            t, env = nodes[g]
            result = run(t, (x,) + env)
            if (g, x) in assumptions and result != bottom:
                raise Limit
            return result
        finally:
            active.remove((g, x))

    try:
        term = (f, atlas.numeral(n))
        if probe:
            t = (0,) if probe == 1 else atlas.numeral(probe)
            term = (((term, t), t), t)
        return run(term, ()) == bottom
    except (RecursionError, Limit):
        return False
    finally:
        test.cache_clear()
        act.cache_clear()
