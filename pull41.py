"""Move a precomposition loop to its argument. See report 119."""

import induct41
import levels41
from symbolic import I, app, free, lam, replace


def rewrites(t):
    if not app(t):
        return
    g, x = t
    if v := levels41.factor(g):
        counts, step, seed = v
        if lam(step) and app(step[0]) and step[0][0] == 1:
            inner = step[0][1]
            if not free(inner, 1):
                op = (replace(inner, I, 1),)
                for c in reversed(counts):
                    op = (c, op)
                yield seed, (op, x)
    for h in rewrites(g):
        yield h, x
    for y in rewrites(x):
        yield g, y


def decide(f):
    if not lam(f):
        return
    for j, u in enumerate(rewrites(f[0])):
        g = (u,)
        if (v := levels41.decide(g)) and v[0] == "yes":
            return "pull-levels", (j, *v[2])
        if v := induct41.decide(g, 2):
            return "pull-observe", (j, *v)
