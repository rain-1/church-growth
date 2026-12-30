"""Finite checks for the 93-bit enumerator. Run python3 check.py, no dependencies.

Open identities are checked with fresh free variables, not test substitutions.
The tests of the fold and selector are examples of the inductions in the paper.
This script does not construct the self-description payload or run its address.
"""
from functools import cache
from itertools import product


# A bound variable is a zero-based de Bruijn index. Strings stay free.
# (t,) represents an abstraction, (t, u) an application.
def app(t, *args):
    for arg in args:
        t = t, arg
    return t


def lam(n, t):
    for _ in range(n):
        t = (t,)
    return t


def blc(t):
    if isinstance(t, int):
        return "1" * (t + 1) + "0"
    if len(t) == 1:
        return "00" + blc(t[0])
    return "01" + blc(t[0]) + blc(t[1])


@cache
def shift(t, delta, depth=0):
    if isinstance(t, str):
        return t
    if isinstance(t, int):
        return t + delta if t >= depth else t
    return tuple(shift(a, delta, depth + (len(t) == 1)) for a in t)


@cache
def subst(t, u, depth=0):
    """Contract the binder outside t, substituting u and closing the gap."""
    if isinstance(t, str):
        return t
    if isinstance(t, int):
        if t == depth:
            return shift(u, depth)
        return t - 1 if t > depth else t
    return tuple(subst(a, u, depth + (len(t) == 1)) for a in t)


def head(t):
    while isinstance(t, tuple) and len(t) == 2:
        op = head(t[0])
        if not (isinstance(op, tuple) and len(op) == 1):
            return op, t[1]
        t = subst(op[0], t[1])
    return t


def nf(t):
    t = head(t)
    return tuple(nf(a) for a in t) if isinstance(t, tuple) else t


def church(n):
    t = 0
    for _ in range(n):
        t = 1, t
    return lam(2, t)


I = lam(1, 0)
K = lam(2, 1)
S = lam(3, app(2, 0, (1, 0)))
Z = church(0)
G = lam(3, app(2, app(2, 1, app(0, S, K)), lam(2, (0, 2))))
U = lam(1, app(0, G, I, 0, 0))
BITS = ("00010101011000000001011110010111101100101100000000101111010011101000"
        "0011000000110111000101010")
PREFIX = "100111000"
CODES = {"K": "11001000", "S": "10110011000010100", "A": "101110010100110000"}


def walk(bits, x):
    # x is at top level. L applies S and K. H binds two fresh variables.
    for b in bits:
        x = app(x, S, K) if b == "0" else lam(2, (0, shift(x, 2)))
    return x


def instructions():
    x = "x"
    assert len(BITS) == 93 and blc(U) == BITS
    assert nf(walk("10", x)) == nf((K, x))
    assert nf(walk("1100", x)) == lam(1, (0, x))
    assert nf(walk("1100110000", x)) == app(x, K, S)
    assert nf(walk("10100", x)) == x
    assert nf(walk("111000", x)) == I
    assert nf(walk(PREFIX, x)) == I
    expected = {"K": (x, K), "S": (x, S), "A": lam(2, (x, (1, 0)))}
    for symbol, bits in CODES.items():
        assert nf(walk(bits, x)) == expected[symbol]
        assert (2 * 2**len(bits) + int(bits, 2)) % 5 == 2
    assert int(PREFIX, 2) == 312 and int(PREFIX, 2) % 5 == 2
    # Compose the three pushes. The complete prefix discards even a free root.
    bits, t = PREFIX, nf(walk(PREFIX, x))
    for symbol in "AASKK":  # (S K) K
        bits += CODES[symbol]
        t = nf(walk(CODES[symbol], t))
    assert t == I
    n = int(bits, 2) - 3
    assert n % 5 == 4 and n > len(bits)


def selection():
    # One fold step exposes the left and right calls in that order.
    assert nf(app(G, "g", "t", "x")) == app(
        "g", app("g", "t", walk("0", "x")), walk("1", "x"))
    for j in range(5):
        leaves = [walk(w, "x") for w in product("01", repeat=j)]
        assert nf(app(church(j), G, I, "t", "x")) == nf(app("t", *leaves))
    # The recurrence a[i+2] = a[i] a[i+1] stabilizes once both entries are I.
    assert nf(app(S, "t", "u", "v")) == app("t", "v", ("u", "v"))
    a = [S, K, Z, (K, Z), I, Z, Z, I, I, I]
    for u, v, w in zip(a, a[1:], a[2:]):
        assert nf((u, v)) == nf(w)
    assert nf(walk("00000", I)) == I
    for n in (9, 14, 19):
        m = church(n)
        assert nf(walk("00", m)) == I
        x0, x1 = walk("0" * n, m), walk("0" * (n - 1) + "1", m)
        assert nf(x0) == K and nf(x1) == walk("1", Z)
        # Distinct free leaves expose which entry became the operator.
        leaves = [f"x{i}" for i in range(n + 6)]
        assert nf(app(m, K, nf(x1), *leaves[2:])) == app(
            leaves[n + 3], Z, leaves[n + 4], leaves[n + 5])
        assert 1 + len(range(n + 4, 2**n)) == 2**n - n - 3


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    instructions()
    selection()
    print("93 bits. Reset, three open instructions, residue, fold and selector checks passed.")
