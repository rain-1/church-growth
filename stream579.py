"""Report 579. Open reductions and period certificates under the binders."""
import vertex573
from branch578 import B, J, left, app, nf, c, lam, K, S, D, I, Z
from observe565 import head

P = D, B


def row(t, arg, num):
    return app(t, *([arg]*num))


def times(f, t, num):
    for _ in range(num):
        t = nf((f, t))
    return t


def cycle(seed, advance, offset=0, cap=32):
    """Return the first repeat, in beta-normal forms. No eta rule."""
    seen = {}
    x = nf(seed)
    for i in range(offset, cap+offset):
        if x in seen:
            return seen[x], i - seen[x]
        seen[x] = i
        x = nf(advance(x))
    raise AssertionError("no periodicity certificate")


def three():
    n = c(3)
    t = left(n)
    r = left((D, n))
    d = D, n
    v = D, d
    u = left(v)
    assert left(n, 3) == I and left(n, 2) == nf((K, Z))
    assert left((D, t)) == I and left(r) == S
    assert nf(app((n, I), (n, (D, left(n, 2))))) == nf((n, (D, (K, Z))))
    assert nf(app((n, (D, (K, Z))), app(n, I, (n, (D, (D, t)))))) == I
    assert nf(app(n, S, (n, (D, r)), "b", "x")) == app(
        "x", ("b", "x"), r, r, r, (("b", "x"), ("x", ("b", "x"))))
    assert u == lam(1, app(0, n, (1,)))
    assert nf(app(n, (D, v), "a")) == nf(row("a", v, 3))
    # Preserve the unknown continuation and avoid even the first huge tower.
    assert nf(app(n, (D, "d"), (D, "d"), (D, "d"))) == nf((row("d", "d", 3), (D, "d")))
    assert nf(app((K, "t"), "d", "d")) == ("t", "d")
    # d V V V = N d V V. Split at V N = N d before the next iteration.
    assert nf((d, v)) == nf((n, d))
    assert nf(app(n, d, "v", v)) == nf((row("v", n, 3), v))
    assert nf(app(n, d, "a")) == row("a", n, 3)
    assert nf((u, (K, "H"))) == nf(("H", (K, (K, "H"))))
    # d_4 = (d d) d d applies the exponent 27 to d and d.
    assert nf((d, d)) == c(27)
    assert nf(app((d, d), "f", "v")) == times("f", "v", 27)
    assert nf((vertex573.SOURCE, c(4))) == vertex573.expected(4)


def prepare():
    # A_1 erases A_2. The remaining P string demands A_3.
    assert left(P) == J and left(J) == nf((S, S)) and left(P, 3) == I
    assert nf((J, "t")) == nf((K, ("t", "t")))
    assert nf(app(J, (K, "t"))) == nf((K, "t"))
    assert cycle(P, lambda t: (t, P), 1) == (9, 4)
    p10 = nf(row(P, P, 9))
    assert nf(app(p10, *"abcd")) == nf(app("a", B, app("b", "c", "d")))
    # First four leaves of A_3. Stop before unfolding J J.
    assert left((D, J)) == lam(1, (0, 0))
    assert nf(app(D, "j", (D, "j"))) == ("j", "j")
    assert nf(app(J, "x", "y")) == ("x", "x")
    for n in (15, 35, 55, 75):
        num = c(n)
        assert nf(row(P, P, 2*n-1)) == p10
        assert nf(app(num, (D, P), "x")) == nf(row("x", P, n))
        assert nf(app(num, (D, (D, J)), "x")) == nf(row("x", (D, J), n))
        # A fresh variable at each sibling. In particular A_2 is between
        # A_1 and A_3 *before* the n trailing B's, inside the B argument.
        args = [(K, p10)] + [f"a{i}" for i in range(2, n+2)]
        t = app(num, B, (num, P), *args)
        expected = row(app("a3", B, app("a4", "a5", "a6"), *args[6:]), B, n)
        assert nf(t) == nf(expected)
        assert head(t, limit=20000) == ("a3", 2*n-3)


def checks():
    three()
    prepare()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    checks()
    print("75 bits. Small inputs and stream proof for 15 modulo 20 checked.")
