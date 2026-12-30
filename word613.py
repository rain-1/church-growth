"""Data word loops with a two-argument compiler and padded self-application.

A match only bounds numerical answers. See report 613 for the proof.
"""
import csv
from pathlib import Path

import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from symbolic import D, app, free, lam, replace


def mark(t, static):
    """0 lower parameter, 1 decreases top height, 2 can stay at the top."""
    if t == 0:
        return 2
    if not free(t):
        return 0 if static(t) else -1
    if not app(t):
        return -1
    a, b = (mark(u, static) for u in t)
    if a < 0 or b < 0:
        return -1
    if b == 2:
        return 2 if a == 0 else -1
    return 1


def word(t, slots):
    """All free variables denote words. No loop over maps."""
    if type(t) is int:
        return 0 <= t < slots
    if app(t):
        return word(t[0], slots) and word(t[1], slots)
    if not lam(t):
        return False

    def outer(u):
        # Remove the x binder only on a subterm independent of x.
        return mark(u, lambda v: word(replace(v, None, 0, -1), slots))

    if outer(t[0]) >= 0:
        return True
    if not lam(t[0]):
        return False

    def grade(u):
        # Under y, for a subterm independent of y.
        return outer(replace(u, None, 0, -1))

    def build(u):
        if mark(u, lambda v: grade(v) in (0, 1)) >= 0:
            return True
        if not app(u):
            return False
        a, b = u
        return ((not free(a) and grade(a) >= 0 and build(b)) or
                (not free(b) and grade(b) in (0, 1) and build(a)))

    return build(t[0][0])


def padding(t):
    """D H, H x b = x b x (K^[p] [x]_q). Return p >= 0 and q > 0."""
    if not (app(t) and t[0] == D and lam(t[1]) and lam(t[1][0])):
        return
    body = t[1][0][0]
    if not (app(body) and body[0] == ((1, 0), 1)):
        return
    a, p = body[1], 0
    while lam(a):
        p += 1
        a = a[0]
    if a == 1 + p:
        return p, 1
    # The innermost binder may be the argument to a composition power.
    if p:
        q = 0
        while app(a) and a[0] == 1 + p:
            a = a[1]
            q += 1
        if a == 0 and q:
            return p-1, q


def method(t):
    if counts := padding(t):
        p, q = counts
        return f"padded-{p}" if q == 1 else f"padded-{p}x{q}"
    if not lam(t):
        return
    body = t[0]
    while app(body) and word(body[1], 1):
        a = body[0]
        if app(a) and homogeneous(a[0]):
            step = a[1]
            while app(step) and homogeneous(step[0]):
                step = step[1]
            if lam(step) and word(step[0], 2):
                return "data-loop"
        body = a


def prove(t):
    if method(t):
        return "below-L"


SOURCE = {
    17237546: r"\m.m (\a.a (\b\c.b (c (c a)))) m",
    17240111: r"\m.m (\a.a (a (\b\c.c (b a)))) m",
    17253283: r"\m.m (\a.a a (\b\c.c (b a))) m",
    17785325: r"\m.m (\a.a (\b\c.c (b a))) m m",
    18672501: r"D (\m\a.m a m (\b\c.m))",
}


def check():
    root = Path(__file__).parent / "results/round606"
    with (root / "open37.csv").open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f)}
    for k, s in SOURCE.items():
        t = named(s)
        assert blc.encode(t) == program(37, k) == rows[k]["program"]
        assert prove(t) == "below-L"
        print(k, method(t))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
