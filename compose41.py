"""Close the application calculus under composition. See note 125."""

import arrows41
import pull41
from symbolic import lam


def forms(f):
    if lam(f):
        yield f
        for u in pull41.rewrites(f[0]):
            yield (u,)


def decide(f):
    for j, g in enumerate(forms(f)):
        if arrows41.prove(g, words=True):
            return j, 0
        if all(arrows41.prove(g, parity=p, words=True) for p in (0, 1)):
            return j, 1
