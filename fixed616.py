"""Finite checks for the five fixed-point arguments in report 616."""
from functools import cache
import csv
import sys
from pathlib import Path
import blc
from blocks_bound import named
from negative42 import observe
from proof37 import homogeneous
from ranges import program
from shortlist35 import nf
from symbolic import app, lam

BODIES = {
    18672417: r"\x\y.x (y x) (y (\z.y))",
    18673874: r"\x\y.y x (y y) (\z.x)",
    18674267: r"\x\y.y (y x x) (\z.y)",
    18675806: r"\x\y.y (y x (\z.y)) x",
    18676176: r"\x\y.y (y x) (\z.y) x",
}
H = {k: named(body) for k, body in BODIES.items()}
SOURCE = {k: (named("D"), h) for k, h in H.items()}
ALL = {*SOURCE.values(), *((h, h) for h in H.values())}
LOOPS = {a for k in (18673874, 18674267) for a in (SOURCE[k], (H[k], H[k]))}


def prove(t):
    if t in ALL:
        return "below-L"
    if not lam(t):
        return
    u = t[0]
    while app(u):
        a, b = u
        if homogeneous(b) and (a in LOOPS or a in ALL and u == t[0]):
            return "below-L"
        u = a


def table(n, height):
    """Check all four product rows of 18675806 with lazy operands.

    M is represented by 0, and -1 represents the constant Z.
    The only large numbers needed here occur as composition counts.
    """
    m = 0
    q = n**n
    z = -1
    k = lambda u: ("k", u)
    p = lambda i, d=n: z if i == -1 else ("p", i, d)
    levels = [z]+list(range(1, height+1))

    @cache
    def mul(x, y):
        if isinstance(x, tuple) and x[0] == "call":
            return mul(mul(x[1], x[2]), y)
        if x == z:
            return m
        if isinstance(x, tuple) and x[0] == "k":
            return x[1]
        if isinstance(x, tuple) and x[0] == "p":
            _, a, d = x
            for _ in range(d):
                result = mul(a, y)
                if result == y:
                    break
                y = result
            return y
        if isinstance(y, tuple) and y[0] == "call":
            return mul(x, mul(y[1], y[2]))
        if x == m:
            if isinstance(y, tuple):
                if y[0] == "k":
                    return y
                assert y[0] == "p"
                return p(y[1], n*y[2])
            if y == m:
                return -2
            return p(y)
        if x == -2:
            assert y in levels
            return p(y, q)
        a = levels[x-1]
        return mul(mul(y, ("call", ("call", y, a), k(y))), a)

    try:
        for i in levels[1:]:
            assert mul(i, z) == p(levels[i-1])
            assert mul(i, m) == (p(levels[i-1], q) if i % 2 else m)
            for j in levels[1:]:
                direct = m if j % 2 else (p(levels[j-2]) if i % 2 else p(levels[i-1]))
                assert mul(i, j) == direct
                for d in (n, q):
                    assert mul(i, p(j, d)) == (m if j % 2 else p(levels[i-1]))
    finally:
        mul.cache_clear()


def check():
    with (Path(__file__).parent / "results/round614/open37.csv").open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f)}
    for k, t in SOURCE.items():
        assert blc.encode(t) == rows[k]["program"] == program(37, k)
        assert prove(t) == prove((H[k], H[k])) == prove(((t, (0, 0)),)) == "below-L"
        assert not prove(((t, named("D")),))
        assert bool(prove((((t, 0), named("D")),))) == (t in LOOPS)
        print(k, rows[k]["program"], "below-L")
    # Open products under binders. Bind x and b, then supply H as a
    # closed operand so every test exercises the actual source.
    for rank, lhs, rhs in (
        (18673874, r"h x (\c.b)", r"b b (\c.x)"),
        (18674267, r"h x (\c.b)", r"b (\c\d.b)"),
        (18674267, r"h x (\c\d.b)", "b"),
        (18676176, r"h x (\c\d.h)", "h x"),
        (18675806, r"h x (\c.b)", "b x"),
        (18675806, "h x h", "h (h x) x"),
        (18672417, r"h x (\c.b)", r"x b b"),
    ):
        def compute(text):
            return nf((named(r"\h\x\b."+text), H[rank]))
        assert compute(lhs) == compute(rhs), rank
    for n in range(4, 10):
        table(n, 12)
    for k, expected in {
        18673874: ["shape", 4],
        18674267: ["shape", 2],
        18675806: ["shape", 2, "shape"],
        18676176: ["shape"]*4,
    }.items():
        seen = [observe(SOURCE[k], i+1, 30000) for i in range(len(expected))]
        assert seen == expected, (k, seen)
    print("Fixed point checks passed, including 18675806 products through height 12.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 50000))
    check()
