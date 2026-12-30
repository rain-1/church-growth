"""Discover a recursive grammar with unbounded counters. See report 511."""
from functools import lru_cache

from frames502 import split
from negative42 import free as open_term
from screen37 import simplify
from symbolic import app, lam, num, numeric, replace, small

N = numeric("input")
H = numeric("pure")
U = numeric("mixed")


class Stop(Exception):
    pass


def closed(t, depth=0):
    if type(t) == int:
        return t < depth
    return num(t) or all(closed(v, depth + lam(t)) for v in t)


def number(t):
    return t == N or app(t) and number(t[0]) and number(t[1])


def powered(t):
    """Recognize f iterated at least n times, including products of counts."""
    if app(t) and number(t[0]):
        v = t[1]
        while app(v) and number(v[0]):
            v = v[1]
        if lam(v):
            return v


def blocks(values):
    """A mixed item must be followed by a pure item, within this very list."""
    prev = mixed = False
    for v in values:
        if v is None or prev and v == U:
            return None
        prev = v == U
        mixed |= prev
    if not prev:
        return U if mixed else H


def analyze(term, fuel=300, *, templates=True):
    def spend(u):
        nonlocal fuel
        fuel -= 1
        if fuel < 0 or not small(u, 210):
            raise Stop

    def template(u, depth=0):
        # The parameter is an unexamined leaf. Substituting U and invoking
        # general application closure here would make the proof circular.
        if u == depth:
            return U
        if kind(u) == H:
            return H
        if lam(u):
            h, args = split(u[0])
            if h == 0:
                return blocks(template(v, depth+1) for v in args)

    @lru_cache(1024)
    def kind(u):
        spend(u)
        if u in (N, H):
            return H
        if u == U:
            return U
        if not closed(u):
            return None
        if lam(u):
            if kind(u[0]) == H:
                return H
            head, args = split(u[0])
            if head == 0:
                g = blocks(kind(a) for a in args)
                if g:
                    return g
            if templates and template(u[0]) == U:
                return U
            return None
        a, b = u
        left, right = kind(a), kind(b)
        if left and right:
            return right
        if lam(a):
            if found := kind(replace(a[0], b)):
                return found
        if f := powered(a):
            y = b
            for i in range(4):
                if g := kind(y):
                    for q in ([g] if g == U else [H, U]):
                        r = kind(replace(f[0], q))
                        if r == H or (q == U and r == U):
                            return q
                if i < 3:
                    y = replace(f[0], y)
                    spend(y)
        return None

    try:
        g = kind(term)
        return "clear" if g == U else "pure" if g == H else None
    except (Stop, RecursionError):
        return None
    finally:
        kind.cache_clear()


def prove(b):
    if open_term(b):
        raise ValueError("closed sources only")
    for j, t in enumerate(dict.fromkeys((b, simplify(b)))):
        if rule := analyze((t, N)):
            return f"{j}-{rule}"
