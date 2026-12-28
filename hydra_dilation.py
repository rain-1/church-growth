"""Periodic edge dilation for H_{d,c}. See report 363.

Each certificate interleaves genuine host steps with checked projections.
This finite test never needs to evaluate the fast-growing functions.
"""
from collections import Counter
from math import gcd

from hydra_stack import at, head, initial, leaf, raw_step, splice
from hydra_universal import contains, limits


def parameters(d, c, weights):
    if type(d) is not int or type(c) is not int or d < 2 or c < 1:
        raise ValueError("need arity >= 2 and a positive copy count")
    g = gcd(d, c)
    if len(weights) != g or any(type(w) is not int or w < 1 for w in weights):
        raise ValueError("need one positive integer per residue modulo gcd(d,c)")
    return (d // g)*sum(weights), (c // g)*sum(weights)


def stretch(t, weights, depth=0):
    """Keep the original root. Stretch its outgoing edges by the given weight."""
    cache = {}

    def visit(node, j):
        key = id(node), j
        if key not in cache:
            forest = []
            for child in node[1]:
                v = visit(child, (j+1) % len(weights))
                for _ in range(weights[j]-1):
                    v = 0, (v,)
                forest.append(v)
            cache[key] = node[0], tuple(forest)
        return cache[key]

    return visit(t, depth % len(weights))


def mass(t):
    return 1 + sum(mass(v) for v in t[1])


def certificate(t, d, c, n, weights):
    """Return one guest successor, guest saves, host step count and deletion credit."""
    D, C = parameters(d, c, weights)
    if type(n) is not int or n < 2:
        raise ValueError("need a common base >= 2")
    limits(t, d)
    p = head(t)
    h = len(p)
    u, saved = raw_step(t, d, c, n)
    expected = stretch(u, weights)
    host = stretch(t, weights)
    limits(host, D)
    steps = credit = saves = 0

    def fire():
        nonlocal steps, host, saves
        host, k = raw_step(host, D, C, n)
        steps += 1
        saves += k

    def project(z):
        nonlocal credit, host
        if not contains(host, z):
            raise ArithmeticError("invalid projection")
        credit += mass(host) - mass(z)
        host = z

    if at(t, p)[0]:
        fire()
        if mass(host) != mass(expected):
            raise ArithmeticError("the positive step may only lower labels")
        project(expected)
    else:
        def repeat(keep_trigger):
            # A single host zero step duplicates the immediate physical
            # parent n times. Retain one, optionally followed by a zero leaf.
            r = head(host)
            if len(r) < 2 or at(host, r) != leaf(0):
                raise ArithmeticError("missing physical zero")
            a, children = at(host, r[:-1])
            residual = a, children[:-1]
            new = (residual, leaf(0)) if keep_trigger else (residual,)
            z = splice(host, r[:-1], new)
            fire()
            project(z)

        pad = weights[(h-1) % len(weights)] - 1
        for _ in range(pad):
            repeat(False)
        if credit < pad*(n-1):
            raise ArithmeticError("insufficient padding credit")
        if h >= 2:
            for _ in range(weights[(h-2) % len(weights)] - 1):
                repeat(True)
        fire()
    if host != expected or saves != saved:
        raise ArithmeticError("host and guest disagree")
    return u, saved, steps, credit


def sample(d, h, active):
    """A nontrivial waiting forest at every ancestor of the active leaf."""
    t = leaf(active)
    for j in reversed(range(h)):
        b = j % 3 + 1 if j >= d else 0
        y = 2 if j+1 >= d else 0
        z = 3 if j+2 >= d else 0
        t = b, (leaf(y), (y, (leaf(z), leaf(0))), t)
    return t


def finish_zero(d, c, n):
    t = initial(0, d)
    k = 0
    while t[1]:
        t, add = raw_step(t, d, c, n)
        k += add
    return k


def check():
    counts = Counter()
    for d in range(2, 7):
        for c in range(1, 6):
            g = gcd(d, c)
            for weights in ((1,)*g, (2,)*g, (2,)+(1,)*(g-1), (1,)*(g-1)+(3,)):
                D, C = parameters(d, c, weights)
                for n in (2, 3):
                    for height in (0, 1, 4):
                        t = initial(height, d)
                        if stretch(t, weights) != initial(height, D):
                            raise ArithmeticError("initial height changed")
                        certificate(t, d, c, n, weights)
                        counts["initial"] += 1
                    for h in range(1, 2*d+2):
                        for b in ((0, 1, 4) if h >= d else (0,)):
                            _, _, steps, _ = certificate(sample(d, h, b), d, c, n, weights)
                            counts["positive" if b else "save" if h == 1 else "repeat"] += 1
                            counts["host steps on samples"] += steps
    # Compare complete save counts separately from the projected simulations.
    for d in (2, 3):
        for D in range(d+1, 5):
            n = 2
            k, K = finish_zero(d, d, n), finish_zero(D, D, n)
            if K < k+(n-1)*(D-d):
                raise ArithmeticError("save gap on a complete trace")
            counts["complete pairs"] += 1
    print(dict(counts))


if __name__ == "__main__":
    check()
