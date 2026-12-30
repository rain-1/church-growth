"""Primitive recursive ceilings by application of projection clocks. Report 613."""
import csv
from functools import cache
from pathlib import Path

import blc
from blocks_bound import named
from negative42 import free, observe
from ranges import program
from screen37 import beta
from shortlist35 import literal
from symbolic import I, app, lam, small

SOURCES = {
    15245527: r"\m.m (\a.a K) m m D",
    17264516: r"\m.m (\a.a K a D) m",
    17265768: r"\m.m (\a.a D a K) m",
    17280981: r"\m.m (\a.a D K a) m",
    17787566: r"\m.m (\a.a K D) m m",
    18681012: r"D (\x.x (x (\a.x (x (\b.a)))))",
    18891586: r"(\m.m (m m)) (\x.x (\a.x (x (\b.a))))",
    18904801: r"(\m.m m m) (\x.x (\a.x (x (\b.a))))",
}


def projection(t):
    if not lam(t):
        return False
    s, t = 0, t[0]
    while lam(t):
        s, t = s+1, t[0]
    return t == s


def numeric(t):
    k = literal(t)
    return k is not None and k > 0


def step(t, env, number):
    """Projection clock with counts supplied by earlier numeric parameters."""
    def block(u, i):
        while app(u) and number(u[0], ("unused",)*(i+1) + env):
            u = u[1]
        return u == i

    if not lam(t) or not app(t[0]) or not block(t[0][0], 0):
        return False
    b = t[0]
    while app(b) and block(b[0], 0):
        b = b[1]
    if block(b, 0) or projection(b) or number(b, ("unused",)+env):
        return True
    if not lam(b) or not app(b[0]) or not block(b[0][0], 1):
        return False
    u = b[0]
    while app(u) and block(u[0], 1):
        u = u[1]
    s = 0
    while lam(u):
        s, u = s+1, u[0]
    return u == s


def strip(t):
    if type(t) is int:
        return t
    u = tuple(strip(x) for x in t)
    return u[1] if app(u) and u[0] == I else u


def prove(t):
    """A positive score has a primitive recursive bound. No claim of totality."""
    if free(t):
        return None

    @cache
    def number(x, env):
        if type(x) is int:
            return env[x] == "N"
        return numeric(x) or app(x) and number(x[0], env) and number(x[1], env)

    @cache
    def value(x, env):
        if type(x) is int:
            return env[x] in ("H", "N")
        if lam(x):
            return (projection(x) or numeric(x) or step(x, env, number) or
                    0 not in free(x[0]) and value(x[0], ("unused",)+env))
        a, b = x
        if not value(b, env):
            return False
        if value(a, env):
            return True
        if lam(a):
            k = "N" if number(b, env) else "H"
            return value(a[0], (k,)+env)
        if app(a) and number(a[0], env):
            while app(a) and number(a[0], env):
                a = a[1]
            return lam(a) and value(a[0], ("H",)+env)
        return False

    try:
        t = strip(t)
        for _ in range(13):
            if value(t, ()) or lam(t) and value(t[0], ("N",)):
                return "below-L"
            u = beta(t)
            if u == t or not small(u, 80):
                break
            t = u
    finally:
        value.cache_clear()
        number.cache_clear()


def outcome(rank, n):
    """Exact numerical answer, 'miss' or 'head-loop' for the eight sources."""
    if rank not in SOURCES or n < 0:
        raise ValueError((rank, n))
    if rank == 15245527:
        return 1 if n == 1 else "miss"
    if rank == 17264516:
        if n >= 9 and n % 6 == 3:
            return "head-loop"
        return n if n in (0, 1, 2, 4, 8) else "miss"
    if rank == 17265768:
        return 0 if n == 0 else "miss"
    if rank == 17280981:
        return n if n in (0, 14) else "miss"
    if rank == 17787566:
        if n >= 3 and n % 2:
            return "head-loop"
        return 4 if n == 2 else "miss"
    return "head-loop"


def check():
    from fold499 import U
    base = Path(__file__).parent / "results/round606"
    for filename in ("open37", "total37"):
        with (base / (filename + ".csv")).open() as f:
            rows = {int(r["rank"]): r for r in csv.DictReader(f)}
        found = [k for k, r in rows.items() if prove(blc.parse(r["program"]))]
        print(filename, len(found), found)
        if filename != "open37":
            continue
        for k, s in SOURCES.items():
            t = named(s)
            assert k in found
            assert blc.encode(t) == rows[k]["program"] == program(37, k)
            limit = (3 if k == 17265768 else 21) if k < 18000000 else 0
            for n in range(limit):
                seen = observe(t, n, budget=20000)
                assert seen is not None and ("miss" if seen == "shape" else seen) == outcome(k, n), (k, n, seen)
    for s in (r"\m.m (\a.a m a D K) m", r"\m.m (\a.m (\b.b D a) m) m",
              r"\m.m (\a.a (a (\b.a (a (\c\d.b))))) m", r"\m.K m (D D)"):
        assert prove(named(s)) == "below-L", s
    for s in (r"\m.m (\a.a (\b\c.c b a)) m", r"\m.m (\a.a (\b.a (a (\c.c b)))) m"):
        assert prove(named(s)) is None, s
    assert prove(U) is None and prove(0) is None
    print("Projection clock checks passed.")


def transfer():
    """Compare only with the earlier clock hits in the four frozen matrices."""
    for n, expected in zip(range(38, 42), (15, 24, 53, 147)):
        file = Path(__file__).parent / "results/round521" / f"matrix{n}.csv"
        with file.open() as f:
            hits = [r for r in csv.DictReader(f) if r["square"]]
        assert len(hits) == expected
        for r in hits:
            assert program(n, int(r["rank"])) == r["program"]
            assert prove(blc.parse(r["program"])) == "below-L", r
        print(n, len(hits), "prior clock hits below L")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
    import sys
    if "--transfer" in sys.argv:
        transfer()
