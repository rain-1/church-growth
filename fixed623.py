"""Wrapper transitions and product collisions in four fixed points, note 623."""
import csv
from pathlib import Path

import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from shortlist35 import nf
from symbolic import app, lam

BODIES = {
    18678100: r"\a\b.a (\c.b) (b a) b",
    18674257: r"\a\b.b (a (b a)) (\c.b)",
    18674286: r"\a\b.a (b (b a)) (\c.b)",
    18670552: r"\a\b.a b (b a (\c.b))",
}
H = {k: named(body) for k, body in BODIES.items()}
SOURCE = {k: (named("D"), h) for k, h in H.items()}
ALL = {*SOURCE.values(), *((h, h) for h in H.values())}
LOOPS = {a for k in H if k != 18670552 for a in (SOURCE[k], (H[k], H[k]))}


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


def wrappers(n):
    def stack(d):
        return [d+n] + [e for j in reversed(range(n)) for e in (d+j-1, d+j)]

    region = {(a, d) for a in range(1, 2*n)
              for d in (a-2, a+1) if d >= 1}
    assert tuple(stack(0)[n:n+2]) in region
    for a, d in region:
        tail = stack(d)[a:]
        p, q = tail[:2]
        if (p, q) not in region:
            assert (a, d) == (2*n-2, 2*n-1)
            assert stack(q)[p:] + tail[2:] == [a, d]


def orbit(n):
    # Table of 18674286, with M, KM and K^2 M represented by 0,1,2.
    p = lambda x: (x+n*n) % 3
    assert p(p(0)) == (0 if n % 3 == 0 else 2)
    if n % 3 == 0:
        assert p(0) == 0
    # In 18670552 check X_j X_1 by adding X_1 X_j(K X_1).
    # KM = z, K X_1 = k, X_1 = x, Q = q, M = m.
    v = "z"
    for j in range(1, n+1):
        operand = {1: "m", 2: "k", 0: "x"}[j % 3]
        v = {("z", "m"): "m", ("m", "k"): "k", ("q", "k"): "k",
             ("k", "x"): "x", ("x", "m"): "q"}[v, operand]
        if (j+1) % 3 == 2:
            assert v in ("q", "m")


def check():
    with (Path(__file__).parent / "results/round620/open37.csv").open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f)}
    for k, t in SOURCE.items():
        assert blc.encode(t) == rows[k]["program"] == program(37, k)
        assert prove(t) == prove((H[k], H[k])) == prove(((t, (0, 0)),)) == "below-L"
        assert not prove(((t, named("D")),))
        assert bool(prove((((t, 0), named("D")),))) == (t in LOOPS)
        print(k, rows[k]["program"], "below-L")
    for rank, lhs, rhs in (
        (18678100, r"h x (\c.b)", r"x (\c\d.b) b (\c.b)"),
        (18674257, r"h x (\c.b)", r"b (\c\d.b)"),
        (18674257, r"h x (\c\d.b)", "b"),
        (18674286, r"h x (\c.b)", r"x b (\c\d.b)"),
        (18670552, r"h x (\c.b)", r"x (\c.b) (b (\c\d.b))"),
        (18670552, r"h x (\c\d.b)", r"x (\c\d.b) b"),
    ):
        def compute(text):
            return nf((named(r"\h\x\b."+text), H[rank]))
        assert compute(lhs) == compute(rhs), rank
    for n in range(5, 151):
        wrappers(n)
        orbit(n)
    print("Wrapper and orbit checks through 150 passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
