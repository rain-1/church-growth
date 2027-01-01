"""Seeded iteration certificates for the full-size race. See report 663."""

from symbolic import app, lam
from tier35 import simplify

K = ((1,),)
R = (((0, 1),),)
FEED_M = ((0, 1),)
FEED_K = ((0, K),)


def tree(t, v):
    """Any application tree over one variable."""
    return t == v or (app(t) and tree(t[0], v) and tree(t[1], v))


def neutral_step(t):
    """λa b.a E Z₁ ... Zᵣ where E is a b-tree and r≥1."""
    if not (lam(t) and lam(t[0])):
        return False
    h = t[0][0]
    while app(h) and h[1] in (1, K):
        h = h[0]
    return h != t[0][0] and app(h) and h[0] == 1 and tree(h[1], 0)


def demand(t, seed):
    """λa.a (λ...a), with a suspended copy of its own iterator."""
    if not (lam(t) and app(t[0]) and t[0][0] == 0):
        return False
    d, x = 0, t[0][1]
    while lam(x):
        d, x = d + 1, x[0]
    if x != d:
        return False
    i = 0
    while lam(seed):
        i, seed = i + 1, seed[0]
    # In the peeled seed, only the original m may occur as clock.
    return app(seed) and seed[1] == t and tree(seed[0], i)


def classify(t):
    """Accept an original parsed closed term, or abstain on a shape mismatch."""
    t = simplify(t)
    if not lam(t) or not app(t[0]):
        return None
    h, seed = t[0]
    if not app(h):
        return None
    if app(h[0]) and tree(h[0][0], 0) and h[0][1] == R:
        if (h[1], seed) in ((0, K), (K, 0)):
            return 'primitive'
    clock, step = h
    if not tree(clock, 0):
        return None
    nested = False
    while app(step) and tree(step[0], 0):
        nested = True
        step = step[1]
    if step == ((0, 0),) and seed == ((((1, 1),),),):
        return 'excluded'
    if demand(step, seed):
        return 'excluded'
    if (step, seed) in ((FEED_M, FEED_K), (FEED_K, FEED_M),
                        (((0, R),), (1,)), (FEED_K, (1,))):
        return 'primitive'
    if seed != 0:
        return None
    if neutral_step(step):
        return 'primitive'
    if step in (
        (((0, (1, K)),),),       # R(a K)
        ((((1, K), 0),),),       # a K b
        ((0, (((1, 3),),)),),    # a (λb c.b m)
        ((0, (((3, 1),),)),),    # a (λb c.m b)
        ((0, ((0, (0, 2)),)),),  # a (λb.b (b m))
        ((1, (((2, 1),),)),),    # m (λb c.a b)
        ((1, ((1, (0, 0)),)),),  # m (λb.a (b b))
    ):
        return 'primitive'
    if lam(step) and lam(step[0]):
        b = step[0][0]
        if app(b) and b[0] == 0 and app(b[1]) and b[1][1] == 0:
            e = b[1][0]
            if app(e) and tree(e, 1):
                return 'excluded'
        if clock == 0 and not nested and app(b) and b[1] == 0:
            if app(b[0]) and b[0][0] == 0 and tree(b[0][1], 1):
                return 'below-I'
    return None
