"""Synthesize two interacting classes of strict functions. See note 111."""

from functools import cache
from itertools import product

from levels41 import factor
from symbolic import I, app, lam

U, B, L, N, C, H, J, ID = range(8)


@cache
def tables():
    family = []
    for hc, hn, hh, jn, jh in product((N, C, U), (N, U), (N, H, U), (N, U, H), (H, N, U, B)):
        t = (
            (U,) * 8,
            (B,) * 8,
            (B,) * 8,
            (U, L, L, N, C, H, J, ID),
            (N,) * 8,
            (U, B, U, hn, hc, hh, U, U),
            (U, B, U, jn, U, jh, B, U),
            tuple(range(8)),
        )
        if all(r[x] == x for r in t for x in r):
            family.append(t)
    return family


def judge(t, op, seed, tail):
    def run(b, env):
        if type(b) == int:
            return env[b]
        if app(b):
            return t[run(b[0], env)][run(b[1], env)]
        if b == I:
            return ID
        if b == (1,) and env[0] == N:
            return C
        return U

    args = [run(b, [N]) for b in tail]
    states = {run(seed, [N])}
    for k in range(1, 7):
        if k >= 2:
            for prev in states:
                result = run(op, [args[0], prev, N])
                for a in args[1:]:
                    result = t[result][a]
                if result in (B, L):
                    return k, result
        states = {
            y
            for s in states
            for y in (H, J)
            if all(b == U or run(op, [x, s, N]) in (B, b) for x, b in enumerate(t[y]))
        }
        if not states:
            return


def decide(f):
    if not lam(f):
        return
    b = f[0]
    tail = []
    while app(b):
        tower = factor(b)
        if tower and tail:
            counts, step, seed = tower
            if counts == [0] and lam(step):
                for i, t in enumerate(tables()):
                    if v := judge(t, step[0], seed, tail):
                        k, result = v
                        return "strict" if result == B else "strict-probe", k, (len(tail), i)
        tail.insert(0, b[1])
        b = b[0]
