"""Additional strict Church verdicts. See notes 195–197."""
from functools import cache

from blocks_bound import named
from race41 import clock
from symbolic import app, lam
from proof37 import homogeneous
from tier35 import simplify


class Unsupported(Exception):
    pass


def require(test):
    if not test:
        raise Unsupported


# Height classes have a finite prefix followed by a cycle. Index i of
# a row is the operator colour, index j of a column the argument colour.
# The displayed tables are proposals. check_table verifies the equations.
EVEN = (3, ("0123456", "0010301", "1101010", "0020202",
            "3313131", "2202020", "1151515"))
ODD = (7, ("012345678", "001032107", "110101010", "002020202", "331313131",
           "220202020", "115151515", "000000000", "777777777"))


def colour(cert, i):
    pre, rows = cert
    return i if i < pre else pre + (i-pre) % (len(rows)-pre)


def orbit(step, x, parity):
    """Cover every positive even count or every odd count >=3."""
    for _ in range(2 + parity):
        x = step(x)
    require(step(step(x)) == x)
    return x


def iterate(cert, a, b, parity):
    return orbit(lambda x: int(cert[1][a][x]), b, parity)


@cache
def check_table(cert, parity):
    pre, rows = cert
    require(1 <= pre < len(rows) and rows[0] == "0123456789"[:len(rows)])
    require(all(len(row) == len(rows) and set(row) <= set(rows[0]) for row in rows))
    for h, row in enumerate(rows):
        for j, d in enumerate(row):
            result = iterate(cert, int(d), h, parity)
            require(result == int(rows[colour(cert, h+1)][j]))
    return cert


def clock_result(length, copies=3):
    """Height colour of D F M at length r*n >= 2. See note 195."""
    require(length >= 2)
    parity = length % 2
    table = check_table(ODD if parity else EVEN, parity)
    a = colour(table, length)
    for _ in range(copies-1):
        a = iterate(table, a, 0, parity)
    return a


def prove_clock(r):
    # At one copy and input one the result is F C_1 = λx.x C_1.
    if r == 1:
        return "no", "clock-one"
    period = 4
    require(all(period % (len(rows)-pre) == 0 for pre, rows in (ODD, EVEN)))
    for n in range(1, max(EVEN[0], ODD[0])+period):
        c = clock_result(r*n, r)
        if c:
            require(c == 1)
            return "no", f"clock-one-binder-{n}"
    return "yes", "periodic-heights"


def test_builder():
    """Abstract evaluation at n=3 for U U (U M), U = T^[3]. Note 196."""
    # N is odd >= 3, U is the exact builder, H a tall odd standard
    # tower over N. x is one tower step. p is odd iteration >= 3.
    table = check_table(ODD, 1)
    require(all(int(i) == 0 for i in table[1][7]))
    require(table[0] == 7 and len(table[1]) == 9)

    def lift(x, count):
        for _ in range(count):
            x = ("x", x)
        return x

    @cache
    def act(a, b):
        if a == "N":
            if b == "N":
                return "N"
            if b[0] == "p":
                return b
            return "p", b
        if a == "U":
            return lift(b, 3)
        if a == "H":
            x = b
            while x[0] == "x":
                x = x[1]
            require(x == "N")
            return "N"
        step, base = a
        if step == "p":
            if base == "U":
                require(b == "N")
                return "H"  # odd height >= 3*3
            return orbit(lambda x: act(base, x), b, 1)
        require(step == "x")
        return act(act(base, b), base)

    x = lift("N", 6)
    for i in range(3):
        x = act(x, lift("U", i))
    require(x == ("p", ("x", "N")))
    return "no", "tower-builder-three"


BUILDER = named(r"\m.(\b.b b (b m)) (m (\a\c.a c a))")
REVERSE_LEFT = named(r"D (\a\b.a (b a (\c.c b)) b)")
REVERSE_RIGHT = named(r"D (\a\b.b a (a (\c.c b)) b)")


def depth_mark(t):
    """0 means height <= h, 1 means height <= h+1 (note 197)."""
    if t == 0:
        return 0
    if t == ((0, 1),):
        return 1
    require(app(t))
    left, right = t
    if left not in (1, (0, 1)):
        depth_mark(left)
    return depth_mark(right)


def depth_family(t):
    # λm.Q F (R m) m or λm.P (Q F (R m)) (R m) m
    if not (lam(t) and app(t[0]) and t[0][1] == 0):
        return False
    u = t[0][0]
    if not (app(u) and u[1] == ((0, 1),) and app(u[0]) and homogeneous(u[0][0])):
        return False
    f = u[0][1]
    if app(f) and f[1] == ((0, 1),) and app(f[0]) and homogeneous(f[0][0]):
        f = f[0][1]
    if not (lam(f) and lam(f[0]) and depth_mark(f[0][0]) == 0):
        return False
    from ait_replay import output
    try:
        return type(output(t, 0, limit=5000)) == int
    except (ValueError, TimeoutError):
        return False


def prove(t):
    """Return a literal Church verdict with its theorem label, or None."""
    try:
        for u in (t, tuple(map(simplify, t)) if app(t) else t):
            if u == BUILDER:
                return test_builder()
            if u == REVERSE_LEFT:
                return "yes", "depth-preservation-left"
            if u == REVERSE_RIGHT:
                return "yes", "depth-preservation-right"
            if depth_family(u):
                return "yes", "depth-preservation"
            if r := clock(u):
                return prove_clock(r)
    except (Unsupported, RecursionError):
        return None
