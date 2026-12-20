"""Induction on powers before and after a diagonal. See note 155."""

from arithmetic import KM, I, M, R, Z, diagonal
from proof37 import homogeneous
from symbolic import app, lam, replace


def parts(t):
    if app(t):
        yield t
        for x in t:
            yield from parts(x)


def family(g):
    if not lam(g):
        return
    b = g[0]
    # The input is index 1 under one final binder.
    if lam(b):
        for h, a in parts(b[0]):
            if not homogeneous(h, 1):
                continue
            u = h, a
            eta = ((1, 0),)
            if a == diagonal(((1, 3), eta)) and b[0] == ((u, 1), eta):
                return "letter"
            if a == diagonal(((1, 0), I)) and b[0] == ((u, 1), (u, 1)):
                return "erase"
    for h, a in parts(b):
        if not homogeneous(h):
            continue
        u = h, a
        if lam(a) and a[0] == (((0, R), 0), ((0, R), 0)) and b == (u, M):
            return "reverse"
        if not lam(a) or not lam(a[0]):
            continue
        y = a[0][0]
        # Both T a b = b a a and T a b = a (b a) make the
        # staircase of operators H_i = T^i M closed under application
        # after adjoining all positive powers (note 156).
        if (
            y in (((0, 1), 1), (1, (0, 1)))
            and app(b)
            and homogeneous(b[1])
            and staircase(b[0], a)
        ):
            return "staircase"
        if y == ((1, 0), I):
            if b == (u, ((replace(u, None, 0, 1), replace(u, None, 0, 1)),)):
                return "erase"
            if b == (((u, M), (u, M)), M):
                return "erase"
        if y == ((1, 0), 0) and b == (((u, u), I), M):
            return "double"
        if y == ((1, (0, I)), 0) and b == ((u, u), M):
            return "double"
        if y == ((1, (1,)), 2) and b == ((u, u), M):
            return "boxes"
        if y == ((0, 1), 2) and b == (((u, M), a), M):
            return "return"
        if y in (((0, 1), I), ((0, 1), 2)) and b == ((u, KM), u):
            return "transfer"
        if y == (0, (0, (2,))) and b == ((u, KM), (u, KM)):
            return "drop"
        if y == (((0, 1), I), 0) and b == ((u, u), M):
            return "fixed"
        w = (((0, I), 0),)
        if y == (((0, 1), w), 0) and b == ((u, w), M):
            return "fixed"
        # U U X = X [S]_(2h). X=U re-exposes a block.
        if app(y) and y[0] == (1, 0) and app(b) and b[0] == (u, u):
            s = y[1]
            if s == 2 and (b[1] == Z or homogeneous(b[1])):
                return "block"
            if s == (3,) and b[1] == M:
                return "pairs"
        if (y == ((1, 0), 2) and b == ((u, u), u)) or (
            y in (((1, 0), I), ((1, 0), 2)) and b == (((u, u), u), M)
        ):
            return "block"


def staircase(b, a):
    # Generate H_i, H_i U_j and arbitrary application trees of these.
    # U_j alone need not belong. The left seed must be M.
    def power(x):
        return app(x) and x[1] == a and homogeneous(x[0])

    if homogeneous(b):
        return True
    if not app(b):
        return False
    if power(b[0]) and b[1] == M:
        return True
    if power(b[1]) and app(b[0]) and power(b[0][0]) and b[0][1] == M:
        return True
    return staircase(b[0], a) and staircase(b[1], a)


def fixed_seed(f):
    # F x = x T x, T a b = b a I b. Check F F up to beta.
    from balance41 import same

    a = diagonal((((0, 1), I), 0))
    x = (((0, a), 0),)
    return same(f, (x, x)) or same(f, (((0, 0),), x))
