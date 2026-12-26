"""A two-class grammar that forces divergence on all inputs >=2. Note 208."""
from symbolic import D, app, lam
from tier35 import simplify


def branch(t):
    """Classify a homogeneous branch with b = G_c, c in Q.

    Return 'G' for the leaf, 'P' for a derived P or None if unsupported.
    Both nonempty marks imply membership in Q.
    """
    if t == 0:
        return "G"
    if app(t):
        a, b = map(branch, t)
        if a and b and (a == "G" or b == "P"):
            return "P"


def recognises(f):
    # F d = d G_d, G_d a b = a (B_1 (... (b (d b)))) b.
    if not (lam(f) and app(f[0]) and f[0][0] == 0):
        return False
    g = f[0][1]
    if not (lam(g) and lam(g[0])):
        return False
    t = g[0][0]
    if not (app(t) and t[1] == 0 and app(t[0]) and t[0][0] == 1):
        return False
    t = t[0][1]
    while t != (0, (2, 0)):
        if not (app(t) and branch(t[0])):
            return False
        t = t[1]
    return True


def prove(t):
    """The family has exactly two Church inputs that normalize, 0 and 1."""
    if app(t) and t[0] == D:
        if recognises(t[1]) or recognises(simplify(t[1])):
            return "no", "permanent-pair-at-two"
