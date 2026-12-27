"""Sufficient weak-head divergence tests for the coupled reset. See note 305."""
from symbolic import app, lam
from blocks_bound import named

STEP = named(r'\x.x (\a\b.b x a)')
BITS = '000101100001100000010110111011010'


def tree(t):
    return t == 0 or app(t) and tree(t[0]) and tree(t[1])


def prove(f):
    """Diverges at weak head on every Church input from four, else unknown."""
    if not lam(f):
        return
    t = f[0]
    while app(t):
        head, seed = t
        if app(head) and head[1] == STEP and tree(head[0]) and tree(seed):
            return 'coupled'
        t = head


def table(q, lower, a, b, powered=False):
    """Even table F(a,b), with lower a conservative lower bound on long counts."""
    if (q < 4 or q % 2 or lower % 2 or lower < q+6 or min(a, b) < 0
            or max(a, b) > lower and not (a >= 3 and b >= 4
                                          and 4-lower <= b-a <= lower-3)):
        raise ValueError('outside region')
    if not a or b == 1:
        return 0
    if not b:
        return a
    if a == 1:
        return b-1
    if b == 2:
        return a % 2 if powered else max(a-q, a % 2)
    if a == 2:
        return b-1 if b % 2 and b <= q+1 else 0
    if b == 3:
        return 0 if a % 2 and a <= q+1 else 2
    return b-1 if (b-a) % 2 else 0
