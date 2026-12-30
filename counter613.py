"""Two nested periods and a head loop. See report 613-counter."""
from functools import cache

import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from negative42 import observe
from symbolic import app, lam

STEP = named(r"\a.a (\b.b a a (\c.b))")
SOURCE = named(r"\m.m (\a.a (\b.b a a (\c.b))) m")


def prove(t):
    if not (lam(t) and app(t[0]) and homogeneous(t[0][1])):
        return
    f = t[0][0]
    if not (app(f) and homogeneous(f[0])):
        return
    while app(f) and homogeneous(f[0]):
        f = f[1]
    if f == STEP:
        return "below-L"


def period(s):
    if s < 2:
        raise ValueError(s)
    return (None, 2, 3, 3+s % 3)[s % 4]


def trace(s):
    """Replay applications independently of the period formula, for s >= 2.

    A numerical index larger than s can only act on another numeral or
    a constant. Check that premise each time. A recursive call here is
    just a signal to compare with the separately proved head loop.
    """
    if s < 2:
        raise ValueError(s)
    m = "num", s
    pending = set()

    class Cycle(Exception):
        pass

    @cache
    def product(x, y):
        if (x, y) in pending:
            raise Cycle
        pending.add((x, y))
        kind, k = x
        if kind == "num":
            if y[0] == "K":
                z = y
            elif y[0] == "num":
                z = "num", s+1  # lower bound, since both indices >= s >= 2
            else:
                assert k == s
                z = "power", (s, y)
        elif kind == "K":
            z = k
        elif kind == "T":
            z = product(product(product(y, k), k), ("K", y))
        else:
            assert kind == "power"
            count, f = k
            z = y
            for _ in range(count):
                z = product(f, z)
        pending.remove((x, y))
        return z

    seen = []
    x = m
    try:
        for i in range(1, s+1):
            x = product(x, ("T", x))
            if x == m:
                seen.append(i)
            else:
                assert x[0] in ("K", "power", "T")
        return seen
    except Cycle:
        assert i == 2
        return None
    finally:
        product.cache_clear()


def check():
    assert blc.encode(SOURCE) == program(37, 17239405)
    assert prove(SOURCE)
    assert prove(named(r"\m.m (m (\a.a (\b.b a a (\c.b)))) (m m)"))
    assert not prove(named(r"\m.m (\a.a (\b.b a a (\c.a))) m"))
    assert [observe(SOURCE, i, budget=200000) for i in range(4)] == [0, "shape", "shape", 3]
    for s in range(2, 122):
        visits = trace(s)
        d = period(s)
        assert visits == (list(range(d, s+1, d)) if d else None)
        assert (s in (visits or ())) == (s % 12 in (3, 6) or s % 60 == 35)
    print(17239405, "direct inputs 0..3, product replay 2..121, visits at 35", trace(35))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
