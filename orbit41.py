"""Induction on a diagonal, a depth bound, or a commuting application."""

import drain41
from arithmetic import KM, I, K, M, R, Z
from balance41 import same, split, wrap
from levels41 import factor
from proof37 import homogeneous
from symbolic import app, free, lam, replace, small
from tier35 import reduce_pass


def square(y):
    # G X (K b) = b^n (K X) and G X M = X^(n^2) (K X).
    x, m, b = 0, 1, 2
    return same((y, wrap(b)), ((m, b), wrap(x))) and same(
        (y, m), ((m, (m, x)), wrap(x))
    )


def repeated(t):
    if not app(t) or not app(t[0]) or not homogeneous(t[0][0]) or not homogeneous(t[1]):
        return
    tower = t[0][1]
    if not (parts := factor(tower)):
        return
    counts, y, seed = parts
    if lam(y) and (seed in (KM, I) or homogeneous(seed)):
        try:
            if drain41.weight(y[0]) == (0, False):
                return "weight"
        except drain41.Outside:
            pass
    if (
        counts == [M]
        and seed == R
        and app(y)
        and app(y[0])
        and y[0][1] == 0
        and y[0][0] == 1
        and homogeneous(y[1], 1)
    ):
        return "reverse"


def commute(y, seed, args):
    # T a T = T (a T), T a I = a I.
    if not (app(y) and y[0] == 0 and seed == M and len(args) == 2 and args[0] == I):
        return False
    if not homogeneous(args[1]):
        return False
    t = replace(y[1], I)
    if free(y[1]):
        return False
    a = 1
    return (
        same(((t, a), t), (t, (a, t)))
        and same(((t, a), I), (a, I))
        and homogeneous(reduce_open(((t, I), args[1])))
    )


def reduce_open(t):
    for _ in range(10):
        if not small(t):
            return
        t = reduce_pass(t)
        if homogeneous(t):
            return t
    return None


def direct(t):
    for (counts, y, seed), args in split(t):
        if commute(y, seed, args):
            return "commute"
        if not args:
            continue
        if seed == I and args == [M] and square(y):
            return "square"
        if (
            counts == [M]
            and seed == KM
            and args[0] == ((0, 1),)
            and all(map(homogeneous, args[1:]))
            and y == (((2, 0), 1),)
        ):
            return "suffix"
        if (
            counts == [M, M]
            and seed == (M, K)
            and y == ((1, 0), 1)
            and all(map(homogeneous, args))
        ):
            return "binder"
        if (
            seed == KM
            and same(replace(y, seed), ((1, 0),))
            and len(args) == 1
            and (args[0] == Z or homogeneous(args[0]))
            and lam(y)
            and marked(y[0]) == 1
        ):
            # A numerical first step and a closure in the class of note 116.
            return "right"


def marked(t):
    if t == 0:
        return 1
    if t in (1, 2, I):
        return 0
    if app(t):
        a, b = map(marked, t)
        if a >= 0 and b >= 0 and a + b < 2:
            return b
    return -1


def decide(f):
    if lam(f):
        return direct(f[0]) or repeated(f[0]) or pairs(f[0])


def pairs(t):
    # X_{i+1} b appends an entire run of X_i to b.
    if not app(t) or not homogeneous(t[1]):
        return
    u = t[0]
    if not (app(u) and u[1] == KM and app(u[0]) and homogeneous(u[0][0])):
        return
    tower = u[0][1]
    if not (parts := factor(tower)) or not homogeneous(parts[2]):
        return
    y = parts[1]
    variable = False
    while app(y) and homogeneous(y[0], 1):
        variable = True
        y = y[1]
    if not lam(y):
        return
    b = y[0]
    count = 0
    while app(b) and b[1] == 1:
        count += 1
        b = b[0]
    if b == 0 and count:
        return (
            "odd-pairs"
            if variable and count % 2
            else "pairs"
            if not count % 2
            else None
        )
