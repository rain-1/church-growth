"""Twelve 36-bit feedback updates with arbitrary numeral clocks, report 601.

A match gives a conditional upper bound below F_(omega*2) eventually.
It does not in general certify termination. See the report for the exact cases.
"""
import csv
from functools import cache
from pathlib import Path

from atlas import numeral
import blc
from blocks_bound import named
from ranges import program
from shortlist35 import literal, nf
from symbolic import app, lam

# These are update bodies under m and a. The last three reversal updates
# also allow an independent numerical parameter in place of m.
BODIES = {
    9374561: r"a (\b\c.a (b (\d.c)))",
    9374673: r"a (\b\c.c a (\d.b))",
    9374730: r"a (\b\c.c (\d.b) a)",
    9374771: r"a (\b\c.c (\d.a) b)",
    9375366: r"a (\b.b a (\c.c b))",
    9375368: r"a (\b.b a (b (\c.b)))",
    9375565: r"a (\b.b (b a) (\c.b))",
    9376101: r"a (a (\b.b a (\c.b)))",
    9376977: r"a (a m (\b\c.c b))",
    9383518: r"a a (\b.b (\c.b) a)",
    9384096: r"a m (a (\b\c.c b))",
    9387137: r"a m a (\b\c.c b)",
}
LIMIT_CLOCK = {9374561, 9374673, 9374730}
STEPS = {r: named(r"\m\a." + body)[0] for r, body in BODIES.items()}
R = named(r"\a\b.b a")


def source(rank):
    return (((0, STEPS[rank]), 0),)


def pure(t, variable=0):
    return t == variable or app(t) and pure(t[0], variable) and pure(t[1], variable)


def contains(tree, subtree):
    return tree == subtree or app(tree) and any(contains(v, subtree) for v in tree)


def prove(t):
    """Return theorem identifier on a syntactic match, without using the rank."""
    if not (lam(t) and app(t[0]) and pure(t[0][1])):
        return None
    h, seed = t[0]
    factors = []
    while app(h) and pure(h[0]):
        factors.append(h[0])
        h = h[1]
    if not factors or not lam(h):
        return None
    for r, step in STEPS.items():
        if h == step:
            if r in LIMIT_CLOCK and (len(factors) != 1 or not contains(seed, factors[0])):
                return None
            return r
    a = h[0]
    if not app(a):
        return None
    if a[0] == 0 and app(a[1]) and a[1][1] == R:
        if app(a[1][0]) and a[1][0][0] == 0 and pure(a[1][0][1], 1):
            return 9376977
    if a[1] == (0, R) and app(a[0]) and a[0][0] == 0 and pure(a[0][1], 1):
        return 9384096
    if a[1] == R and app(a[0]) and a[0][1] == 0:
        u = a[0][0]
        if app(u) and u[0] == 0 and pure(u[1], 1):
            return 9387137


def shape(rank, n):
    """Exact readout on the original sources, or None when using only a bound."""
    if rank not in BODIES or n < 0:
        raise ValueError((rank, n))
    if n < 2:
        return 0 if n == 0 else "miss"
    if rank in LIMIT_CLOCK | {9383518, 9384096}:
        return "miss"
    if rank == 9375368:
        if n % 2:
            return "wh-diverge"
        return "feedback" if not n % 3 else "miss"
    if rank == 9375565:
        if n % 3 and n % 6 != 1:
            return "miss"
        period = 2 if not n % 3 else 5
        return n if not n % period else "miss"
    if rank == 9376101:
        if n % 6 == 5:
            return "miss"
        return n if not n % (5 if n % 3 == 2 else 4) else "miss"
    if rank == 9374771 and n in (2, 3):
        return "miss"


def power(f, q, z):
    for _ in range(q):
        z = f, z
    return z


def seed_visits(rank, n, rounds):
    """Finite control for the two periodic laws. Return visits to the seed.

    Intern applications and share the reduced operators. Use only beta
    contractions for T, K and the supplied C_n. In particular this routine
    does not assume any of the wrapper, arithmetic or recurrence lemmas.
    """
    if rank not in (9375565, 9376101) or n < 2:
        raise ValueError((rank, n))
    nodes = []

    @cache
    def put(*tag):
        nodes.append(tag)
        return len(nodes)-1

    def apply(head, *args):
        for v in args:
            head = put("app", head, v)
        return head

    seed = put("M", 0)

    @cache
    def reduce(z):
        node = nodes[z]
        if node[0] != "app":
            return z
        _, x, y = node
        op, b = nodes[reduce(x)]
        if op == "M":
            return put("power", y)
        if op == "K":
            return reduce(b)
        if op == "power":
            for _ in range(n):
                y = reduce(apply(b, y))
            return y
        assert op == "T"
        first = apply(y, b) if rank == 9375565 else b
        return reduce(apply(y, first, put("K", y)))

    x = seed
    visits = []
    for i in range(1, rounds+1):
        t = put("T", x)
        x = reduce(apply(x, t if rank == 9375565 else apply(x, t)))
        if x == seed:
            visits.append(i)
    return visits


def check():
    path = Path(__file__).parent / "results/round597/open.csv"
    with path.open() as stream:
        old = {int(r["rank"]): r["program"] for r in csv.DictReader(stream)
               if r["bits"] == "36"}
    for r in BODIES:
        t = source(r)
        assert blc.encode(t) == old[r] == program(36, r)
        assert prove(t) == r
        assert nf((t, numeral(0))) == numeral(0)
        assert literal(nf((t, numeral(1)))) is None
        step = STEPS[r]
        assert prove((((0, step), (0, 0)),)) == r
        assert prove((((0, (0, step)), 0),)) == (None if r in LIMIT_CLOCK else r)
        assert prove(((((0, 0), step), 0),)) == (None if r in LIMIT_CLOCK else r)
        assert prove((((0, step), R),)) is None
        print(r, [shape(r, n) for n in range(2, 9)])

    for r in LIMIT_CLOCK | {9374771}:
        for n in range(2, 4):
            assert literal(nf((source(r), numeral(n)))) is None
    for r in (9376977, 9384096, 9387137):
        larger = named(r"\m.m (\a." + BODIES[r].replace("m", "(m m)") + ") m")
        assert prove(larger) == r
        bad = named(r"\m.m (\a." + BODIES[r].replace("m", "(m a)") + ") m")
        assert prove(bad) is None
    for n in (2, 3):
        assert nf((source(9384096), numeral(n))) == nf((numeral(n), R))
    assert prove(named(r"\m.m (\a.a (\b\c.c b a)) m")) is None

    for n in range(2, 13):
        a = 2 if n % 3 == 0 else 5 if n % 6 == 1 else None
        b = 4 if n % 3 != 2 else 5 if n % 2 == 0 else None
        for r, period in ((9375565, a), (9376101, b)):
            expected = list(range(period, 33, period)) if period else []
            assert seed_visits(r, n, 32) == expected
            assert (shape(r, n) == n) == (n in expected)
    print("checked seed visits through 32 iterations on inputs 2 through 12")

    # Open beta identities. A and B here use arbitrary parameters b and c.
    t = named(r"\a\x\y.y (\z.a) x")
    a, b = (t, 0), (t, 1)
    k = named("K")
    z = 2
    for q in range(1, 6):
        assert nf((power(a, q, z), 3)) == nf(((3, (k, 0)), power(a, q-1, z)))
        assert nf(((numeral(q), (a, z)), b)) == nf(fold_args(b, [(k, 0), z] * q))
        assert nf((power(R, q, 0), power(R, q, R))) == nf((0, R))

    # Height law for 9383518. The active T_i is not itself a stored power.
    # Check each cell on three multiplicities by reducing to earlier cells.
    table = {(0, 0): 0}

    def iterate(i, count, j):
        if not i:
            return j  # left operator is a numeral, not an iteration at level zero
        for _ in range(count):
            j = table[i, j]
        return j

    for d in range(1, 81):
        table[0, d], table[d, 0] = d, 0
        for i, j in [(d, k) for k in range(1, d)] + [(k, d) for k in range(1, d+1)]:
            for q in (2, 3, 7):
                h = iterate(j, 2*q-1, j-1)
                for p in (2, 3, 5):
                    assert iterate(h, p, i-1) == ((i-1) if j % 2 else 0)
            table[i, j] = i-1 if j % 2 else 0
        assert all(iterate(d, q, d) == 0 for q in (2, 3, 4))
    print(len(table), "height cells including the numerical axes")


def fold_args(a, operands):
    for b in operands:
        a = a, b
    return a


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("replay needs assertions")
    check()
