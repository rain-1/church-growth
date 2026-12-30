"""Two-step self-application reset. See report 596 for the general proofs.

Use finite forward reductions on symbolic atoms. Never expand the answer at
two. The recognizer works with clocks and seeds of arbitrary size.
"""
from functools import lru_cache
from itertools import product
from math import comb

from atlas import numeral
import blc
from blocks_bound import named
from ranges import rank
from shortlist35 import nf
from symbolic import app, lam

STEP = named(r"\x.x x (\a\b.b a x)")
SOURCE = named(r"\m.m (\x.x x (\a\b.b a x)) m")


def pure(t):
    return t == 0 or app(t) and pure(t[0]) and pure(t[1])


def clock(term):
    """Return (outer factors, numerical seed) in the theorem, else None."""
    if not (lam(term) and app(term[0]) and pure(term[0][1])):
        return None
    h, seed = term[0]
    factors = []
    while app(h) and pure(h[0]):
        factors.append(h[0])
        h = h[1]
    if factors and h == STEP:
        return tuple(factors), seed


def rounds(term, n, cap=10**9):
    """A miss or the capped count of scoring rounds. None means unrecognized."""
    if n < 0 or cap < 1:
        raise ValueError("expected a natural input and a positive cap")
    parts = clock(term)
    if not parts:
        return None
    factors, seed = parts
    if n == 0:
        def identity(t):
            return t != 0 and (not identity(t[0]) or identity(t[1]))
        return 0 if not all(map(identity, factors)) and not identity(seed) else "miss"
    if n % 2:
        return "miss"

    def index(t, stop):
        if t == 0 or stop <= 2:
            return min(n, stop)
        base = index(t[1], stop)
        exponent = index(t[0], stop.bit_length())
        return min(stop, base**exponent)

    h = 1
    for t in factors:
        h = min(2*cap, h*index(t, 2*cap))
    return h//2


@lru_cache(None)
def path_count(leaves):
    """Number of clock/seed parses using exactly this many input leaves."""
    def trees(k):
        return comb(2*k-2, k-1)//k

    return sum(trees(i)*(trees(leaves-i)+path_count(leaves-i))
               for i in range(1, leaves))


def check_table():
    """Check all premises of the mutual induction on the three data sorts."""
    cells = dict(N=("N", "B", "C"), B=("N", "N", "N"), C=("NB", "B", "NB"))

    def mul(left, right):
        return set().union(*(set(cells[a]["NBC".index(b)])
                             for a in left for b in right))

    for x, y in product("BC", "NBC"):
        target = mul(x, y)
        # Feeding an entire list, start with y or with any earlier pair result.
        for start in {y} | target:
            for a in ("NB" if x == "B" else "NBC"):
                assert mul(mul(start, a), "N" if x == "B" else "B") <= target
    assert mul(mul("NBC", "N"), "B") <= set("NB")
    assert mul("NB", "N") == {"N"}


def check():
    bits = blc.encode(SOURCE)
    assert len(bits) == 37 and rank(bits) == 17253322
    assert clock(SOURCE) == ((0,), 0)
    assert nf((SOURCE, numeral(0))) == numeral(0)
    one = numeral(1)
    assert nf((SOURCE, one)) == nf((named(r"\x\a\b.b a x"), one))
    assert clock(named(r"\m.m (\x.x (\a\b.b a x)) m")) is None
    assert clock(named(r"\m.m (\x.x x (\a\b.b x a)) m")) is None
    assert clock(named(r"\m.m (\x.x x (\a\b.b a x)) I")) is None
    assert [path_count(k) for k in range(2, 6)] == [1, 3, 9, 28]
    assert rounds(SOURCE, 12) == 6 and rounds(SOURCE, 13) == "miss"
    assert rounds((((0, (0, STEP)), 0),), 12) == 72
    assert rounds(((((0, 0), STEP), 0),), 4) == 128
    assert rounds(((((0, 0), STEP), 0),), 10000) == 10**9
    check_table()
    # X, Y, Z are distinct open variables. nf reduces under lambdas, no eta.
    x, y, z = 0, 1, 2
    op = named(r"\x\a\b.b a x")
    a = op, x

    def times(f, k, v):
        for _ in range(k):
            v = f, v
        return v

    def eq(s, t):
        assert nf(s) == nf(t)

    count = 0
    for q in range(2, 7):
        u = numeral(q), a

        def v(j):
            return times(a, j, u)

        def h(j):
            return times(a, j, x)

        eq((STEP, u), ((x, v(q-1)), u))
        count += 1
        for i in range(1, 6):
            eq((v(i), u), (v(q+i-1), x))
            eq((v(i), ((op, z), y)), (((v(i-1), y), z), x))
            eq((v(1), h(i)), ((h(q+i-1), x), x))
            eq(((a, y), numeral(i)), times(y, i, x))
            eq((v(1), numeral(i)), h(q*i))
            count += 5
    print(f"37.{rank(bits)} {bits}, {count} open beta identities")
    print("family sizes", {29+4*k: path_count(k) for k in range(2, 7)})


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("replay needs assertions")
    check()
