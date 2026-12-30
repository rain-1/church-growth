"""Fixed point tests from report 607. Unknown syntax receives no verdict."""
import csv
from pathlib import Path
import sys

import blc
from atlas import numeral
from blocks_bound import named
from negative42 import observe
from ranges import program
from shortlist35 import nf, literal
from symbolic import app, lam

BODIES = {
    18671657: r"\m\a.m (\b.a) (a a m)",
    18672166: r"\m\a.a m a (m (\b.a))",
    18675871: r"\m\a.m (a (\b.b a)) m",
    18676042: r"\m\a.a m (a (\b.a)) m",
    18676409: r"\m\a.a m (\b.a) a m",
    18678217: r"\m\a.m (a m) (\b.a) a",
    18679944: r"\m.m (\a.m (a (\b\c.c) a))",
    18679946: r"\m.m (\a.m (m (\b.a) a))",
    18680322: r"\m.m (\a.m (\b.a) (m a))",
    18903553: r"\m\a.a (m m (\b.a))",
    19600264: r"\m.m (\a\b.b a b m)",
}
D = named("D")
H = {k: named(b) for k, b in BODIES.items()}
UNARY = {H[k] for k in (18679944, 18679946, 18680322)}
STRICT = {H[k] for k in (18672166, 18675871, 18676042, 18678217)}
READ_ONCE = (18671657, 18676409, 18903553)


def source(k):
    if k == 19600264:
        return H[k], D
    return (named(r"\x.x x x") if k == 18903553 else D), H[k]


def tree(t, leaf):
    return t == leaf or app(t) and tree(t[0], leaf) and tree(t[1], leaf)


def fatal(t):
    if not app(t):
        return False
    if t == source(19600264):
        return True
    # Any tree on a single unary source with at least two leaves loops.
    if any(tree(t, h) for h in UNARY):
        return True
    if t[1] in UNARY and lam(t[0]) and app(t[0][0]) and tree(t[0][0], 0):
        return True
    return fatal(t[0])


def prove(t):
    if app(t) and t[0] == D and t[1] in STRICT:
        return "below-L"
    if any(t == source(k) for k in READ_ONCE) or fatal(t):
        return "below-L"
    if not lam(t):
        return
    u = t[0]
    while app(u):
        a, b = u
        if fatal(u):
            return "below-L"
        if tree(b, 0):
            if u == t[0] and any(a == source(k) for k in READ_ONCE):
                return "below-L"
            if app(a) and a[0] == D and a[1] in STRICT:
                return "below-L"
        u = a


def power(f, n, z):
    for _ in range(n):
        z = f, z
    return z


def check():
    with (Path(__file__).parent / "results/round606/open37.csv").open() as f:
        rows = {int(r["rank"]): r["program"] for r in csv.DictReader(f)}
    for k in BODIES:
        f = source(k)
        assert prove(f) == "below-L"
        assert blc.encode(f) == program(37, k) == rows[k]
        print(k, rows[k], "below-L")
    for h in UNARY:
        assert prove((named(r"\x.x (x x) x"), h))
        assert prove(((h, h), D))
        assert not prove((named(r"\x.x"), h))
    for h in STRICT:
        assert prove(((((D, h), (0, 0)), D),))
        assert not prove((((D, h), D),))
    for k in READ_ONCE:
        assert prove(((source(k), (0, 0)),))
        assert not prove((((source(k), (0, 0)), D),))
    assert not prove((D, named(r"\m\a.m a (a m (\b.a))")))
    x, y = 0, 1
    assert nf((source(18903553), x)) == (x, x)
    for n in range(1, 3):
        assert literal(nf((source(18903553), numeral(n)))) == n**n
    # Replay the first return after a failure using the original syntax.
    # Graph.read checks the full numeral spine, without eta expansion.
    saved = sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(saved, 50000))
        for k, expected in [(18676409, [1, "head-loop", "head-loop", 4]),
                            (18678217, [1, 2, 3, 4, "head-loop"])]:
            got = [observe(source(k), n, budget=140000)
                   for n in range(1, len(expected)+1)]
            assert got == expected, (k, got)
            print(k, "direct observations at 1 onwards", got)
    finally:
        sys.setrecursionlimit(saved)
    # Against a fresh operand, the penultimate tower exposes a rigid head.
    K = named(r"\x\y.x")
    h = H[18671657]
    for q in range(4, 10):
        w = power(h, q, power(K, q+1, x))
        assert nf(w) == nf((K, x))
        w = power(h, q, power(K, q-1, x))
        assert nf((w, y)) == nf(((x, (y, (K, x))), ((y, y), (h, (K, x)))))
    h = H[18680322]
    step = named(r"\m\a.m (\b.a) (m a)")
    for i in range(1, 9):
        assert nf((power(step, i, h), x)) == nf(power(x, i, (h, x)))
    print("Fixed point checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
