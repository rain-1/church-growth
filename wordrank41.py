"""Exact ranks for words of composition operators. See note 125."""

import levels41
from symbolic import app, lam


class Outside(Exception):
    pass


def rank(t, env):
    if type(t) == int:
        if env[t] is None:
            raise Outside
        return env[t]
    if app(t):
        return max(rank(t[0], env) - 1, rank(t[1], env))
    if not lam(t[0]):
        raise Outside
    # λa b.u1 (... (uk b)), with a among the letters. Every other
    # letter must be a word constructed independently of a and b.
    v = t[0][0]
    seen = False
    h = 0
    while app(v):
        x, v = v
        if x == 1:
            seen = True
        else:
            h = max(h, 1 + rank(x, (None, None) + env))
    if seen and v == 0:
        return h
    raise Outside


def decide(f):
    if not lam(f):
        return
    t = f[0]
    # rank zero means an ordinary positive numeral.
    suffix = []
    while app(t):
        if tower := levels41.factor(t):
            counts, step, seed = tower
            try:
                v = rank(seed, (0,))
                out = [rank(x, (0,)) for x in reversed(suffix)]
                states = [v]
                for _ in range(12):
                    v = rank(step, (v, 0))
                    states.append(v)
                for n in range(2, 13):
                    h = levels41.height(counts, n, 12, 1)
                    if h == 12 and states[12] < states[11]:
                        continue
                    r = states[h]
                    for a in out:
                        r = max(r - 1, a)
                    if r > 0:
                        return n, (len(suffix), h, r)
            except Outside:
                pass
        suffix.append(t[1])
        t = t[0]
