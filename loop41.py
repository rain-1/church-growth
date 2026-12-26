"""Literal numericality obstruction via delayed self-application. Note 210."""
from blocks_bound import named
from proof37 import homogeneous
from symbolic import D, app, lam
from tier35 import simplify


def g(d):
    """G_d a b = d b a b b. Supply d already lifted under both binders."""
    body = (((d, 0), 1), 0), 0
    return ((body,),)


F = named(r"\d.d (\a\b.d b a b b)")
B = g(g(F))


def family_a(a):
    if not (lam(a) and lam(a[0])):
        return False
    t = a[0][0]
    for v in (0, 0, 1, 0):
        if not (app(t) and t[1] == v):
            return False
        t = t[0]
    return bool(homogeneous(t, 2))


def prove(t):
    """Every recognized program lacks a weak head normal form at input 2."""
    if app(t) and t[0] == D and (t[1] == F or simplify(t[1]) == F):
        return "no", "delayed-self-application"
    if not lam(t):
        return None
    u = t[0]
    while app(u):
        left, v = u
        if homogeneous(v):
            # λm.D F V ..., or λm.K G_H B V ... with independent
            # application trees K,H,V in m and arbitrary spare arguments.
            if left == (D, F):
                return "no", "delayed-self-application"
            if app(left) and left[1] == B and app(left[0]):
                k, a = left[0]
                if homogeneous(k) and family_a(a):
                    return "no", "delayed-self-application"
        u = left
    return None
