"""Strict decisions found during the race audit. Notes 268–269."""
from blocks_bound import named
from correlated42 import prefix
from proof37 import homogeneous
import record_negative
from stack_round42 import split
from symbolic import D, app, lam
from tier35 import simplify


L = named(r"\b.b (\c.b)")
G = named(r"\m\a.(\b.b (\c.b)) (a m (a a))")


def diagonal(t):
    # G G M = L (M G (M M)). Also take arbitrary homogeneous clocks and seeds.
    if t in ((D, G), (G, G)):
        return True
    if lam(t) and app(t[0]) and t[0][0] == L:
        u = t[0][1]
        return (app(u) and app(u[0]) and u[0][1] == G
                and homogeneous(u[0][0]) and homogeneous(u[1]))


def append_power(t):
    if not lam(t):
        return False
    for _, op, seed, tail in split(t[0]):
        if not (homogeneous(seed) and len(tail) >= 2 and all(map(homogeneous, tail))):
            continue
        # The clock iterates λx.x T, where T a b = a (b M ... M).
        if not (app(op) and op[0] == 0 and lam(op[1]) and lam(op[1][0])):
            continue
        body = op[1][0][0]
        if not (app(body) and body[0] == 1 and app(body[1])):
            continue
        v = body[1]
        while app(v) and homogeneous(v[1], 3):
            v = v[0]
        if v == 0:
            return True
    return False


def prove(t):
    negative = record_negative.prove(t)
    if negative:
        return 'no', negative, int(negative.rsplit('-', 1)[1])
    for f in (t, simplify(t)):
        if diagonal(f) and prefix(t):
            return 'yes', 'erased-copy'
        if append_power(f) and prefix(t):
            return 'yes', 'append-power'
