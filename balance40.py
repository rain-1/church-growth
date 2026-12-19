"""Cancellation and parity in powers of argument-transforming functions."""

from arithmetic import I, K, M, Z, diagonal, it
from families40 import factors
from proof37 import homogeneous
from symbolic import app, lam


def spine(t):
    tail = []
    while app(t):
        t, a = t
        tail.append(a)
    return t, tail[::-1]


def height(t):
    """Number of unused binders above the innermost original variable."""
    k = 0
    while lam(t):
        k += 1
        t = t[0]
    return k if t == k else None


def transform(t):
    # U a b = a (K^p b) e_1 ... e_q
    if lam(t) and lam(t[0]):
        op, args = spine(t[0][0])
        if op == 1 and args:
            p = height(args[0])
            if p is not None:
                return p, args[1:]


def offset(t):
    # V x = K^k x or x e_1 ... e_k
    if lam(t):
        k = height(t[0])
        if k is not None:
            return k
        x, args = spine(t[0])
        if x == 0:
            return -len(args)


def identity(t):
    if not (app(t) and app(t[0])):
        return False
    (n, u), right = t
    if not (app(right) and right[0] == n):
        return False
    v = right[1]
    result = transform(u)
    if not result:
        return False
    p, args = result
    q = len(args)
    d = offset(v)
    if d is not None and p + d == q:
        return True
    # (U^n U^n) b. One outgoing argument activates the second iterator.
    if q and (r := transform(v)):
        return p == q + len(r[1])
    return False


def long_clock(t):
    if not app(t) or not homogeneous(t[1]):
        return False
    b = t[0]
    if not app(b):
        return False
    ns, op = factors(b[0])
    # Each factor is >= n and has the parity of n. A nonlinear
    # factor is >= n^n. Require at least n+2 steps.
    if not (len(ns) >= 2 or any(homogeneous(a) > 1 for a in ns)):
        return False
    return bool(b[1] == (M, K) and op == ((0, 1),))


def decide(f):
    if rule := clocks(f):
        return rule
    if rule := under_binders(f):
        return rule
    if not lam(f):
        return
    t = f[0]
    if lam(t) and app(t[0]) and app(t[0][0]) and t[0][0][0] == 1 and identity(t[0]):
        return "balanced"
    if (
        app(t)
        and homogeneous(t[1])
        and app(t[0])
        and app(t[0][0])
        and t[0][0][0] == M
        and identity(t[0])
    ):
        return "balanced"
    if app(t) and app(t[0]) and t[0][0] == t[0][1] and app(t[0][0]):
        h, u = t[0][0]
        if homogeneous(h) and u == diagonal(((1, 0), 0)) and t[1] == Z:
            return "double-copy"
    if lam(t) and app(t[0]) and app(t[0][0]) and t[0][0][0] == t[0][0][1]:
        a = t[0][0][0]
        if app(a) and a[0] == 1:
            if a[1] == diagonal(((1, 0), 0)) and t[0][1] == I:
                return "double-copy"
            if a[1] == diagonal(((1, 0), I)) and t[0][1] == a:
                return "double-copy"
    if long_clock(t):
        return "long-append"
    if app(t) and homogeneous(t[1]) and app(t[0]) and homogeneous(t[0][1]):
        loop = t[0][0]
        if app(loop) and loop[1] == M:
            ns, op = factors(loop[0])
            if op == ((0, K),) and (len(ns) >= 2 or any(homogeneous(a) > 1 for a in ns)):
                return "long-K"
    if t == it(((0, I),), it(diagonal((1, (1,))), M)):
        return "peel-I"
    if t == it(diagonal(((1, 0), I)), it(K, M)):
        return "append-I"


def under_binders(f):
    if not (lam(f) and app(f[0])):
        return
    left, right = f[0]
    if right == Z and app(left):
        ns, u = factors(left[0])
        if ns and lam(u) and lam(u[0]) and lam(u[0][0]):
            t = u[0][0][0]
            if app(t) and t[0] == 1:
                return "zero-projection"
    if not (app(left) and left[0] == right and homogeneous(right)):
        return
    u = left[1]
    if not (lam(u) and lam(u[0]) and lam(u[0][0])):
        return
    t = u[0][0][0]
    base, args = spine(t)
    if base != 2:
        return
    if len(args) == 3 and args[:2] == [K, 0]:
        return "bury"
    if len(args) == 2 and args[1] == (1,):
        a = args[0]
        if lam(a) and app(a[0]) and a[0][0] == 0:
            return "strip"


def clocks(f):
    if not (lam(f) and app(f[0])):
        return
    left, right = f[0]
    ns, op = factors(left)
    if ns and right == M and lam(op) and app(op[0]) and op[0][0] == 0:
        base, args = spine(op[0][1])
        if base in (0, 1) and len(args) == 3 and args[0] == K and args[1] in (0, 1) and M in ns:
            return "reload"
    if (
        ns
        and right == Z
        and all(x == M for x in ns)
        and len(ns) % 2 == 0
        and op == (((0, (((2,),),)), 1),)
    ):
        return "reload-pair"
    if not (homogeneous(right) and app(left)):
        return
    ns, op = factors(left[0])
    if not ns:
        return
    if (
        op == diagonal((1, (0, (2,))))
        and left[1] == I
        and (len(ns) >= 2 or any(homogeneous(a) > 1 for a in ns))
    ):
        return "history"
    if op == diagonal(((1, (1,)), 0)) and left[1] == (1,):
        return "alternating"
    if op == diagonal((((1, (1,)), 1), 0)) and left[1] == I:
        return "identity"
