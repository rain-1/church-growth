"""Report 580. Reverse the last two operands of the 79-bit tree.

The unbounded proofs are in the report. The finite checks use beta only,
with distinct markers for every skipped sibling and no fuel assumptions.
"""
import blc
import root575
from branch578 import A, B, C, D, I, J, K, M, S, Z, app, c, flow, head, lam, lc, left, nf

STEP = lam(2, app(1, app(0, S, K), (1, lam(1, (0, 1))), 0))
SOURCE = lam(1, app(0, STEP, 0, 0))
BITS = "0001010110000001010111001011000000001011110100111010000011001110000110110101010"
P = D, B
R = D, Z


def outcome(n):
    """The root domain theorem. No Church numeral is constructed here."""
    if type(n) is not int or n < 0:
        raise ValueError("expected a natural number")
    if n < 3:
        return "normal"
    return "infinite-lambdas" if n % 20 == 0 else "no-weak-head"


def tree(h, n, x):
    if not h:
        return c(n), x
    return app(tree(h-1, n, app(x, S, K)), tree(h-1, n, (D, x)), x)


def many(t, x, k):
    return app(t, *([x]*k))


def small():
    assert len(BITS) == 79 and blc.parse(BITS) == SOURCE
    assert nf(app(STEP, "g", "x")) == nf(app("g", app("x", S, K), ("g", (D, "x")), "x"))
    for i, t in enumerate([I, C]):
        assert nf((SOURCE, c(i))) == nf(tree(i, i, c(i))) == t
    # Cut the shared tower calculation before the variable d is interpreted.
    n = c(2)
    d = D, n
    v = D, d
    assert left(n) == C and left(n, 2) == Z
    assert nf(app(n, Z, "r1", C, "r2", n)) == ("r2", n)
    f = lam(1, (0, (0, (1,))))
    assert left(d) == f
    assert nf(app(n, v, "a")) == nf(app("a", d, d))
    w = lam(1, app(0, "d", "d"))
    assert nf((f, w)) == many("d", "d", 4)
    assert nf((d, d)) == c(4)
    # At three the height-one sibling is erased. Isolate the last two leaves.
    n = c(3)
    t = left(n)
    d = D, n
    v = D, d
    y = left(d)
    assert left(n, 3) == I and left(t) == nf((K, Z))
    assert nf(app(n, I, (n, (D, left(t))), left(t), "r2", t, "r3", n)) == ("r3", n)
    assert left(y) == S and left(v) == lam(1, app(0, n, (1,)))
    assert nf(app(K, (K, "h"), v)) == nf((K, "h"))
    assert nf((y, (K, "h"))) == "h"
    assert nf(app(n, S, (n, (D, y)), y, (K, "h"), d, n)) == nf(
        app("h", y, y, y, ("h", "h"), d, n))
    assert flow((y, y), 1) == 63
    for i, depth, events in [(4, 4, 1117), (5, 5, 1921), (6, 5, 670)]:
        assert flow((SOURCE, c(i)), depth) == events


def traps():
    # The M argument in report 575 uses the S-only version of the lemma.
    assert not root575.saturate()((2, 2, 2))
    assert left((D, M)) == A and left(A) == C and left(C) == Z
    assert left((D, A)) == lam(1, app(0, (1,), 0, (1,)))
    assert flow((A, A), 1)
    assert flow(app(M, M, M), 1)
    assert flow(many((D, M), (D, M), 2), 1)
    for n in (3, 5, 11):
        assert nf(many(M, Z, n+1)) == Z
        assert nf(many(R, R, n-1)) == nf(R)
        assert nf(many(R, R, n)) == I
        assert nf(many(R, Z, n)) == I
        for op, seed in [(A, M), (left((D, A)), A)]:
            w = lam(1, many(0, "d", n))
            suffix = [w] if seed == M else [w, (K, w)]
            assert nf((op, w)) == nf(app(many("d", "d", 2*n-2), *suffix))
    # A finite unfolding of the large-operand prefix, on fresh symbols.
    assert nf(app(S, S, "a", "x", "y")) == app("x", "y", app("a", "x", "y"))


def marked_s(n):
    """Compress the S recurrence except its initial two operands.

    Tag every right sibling from r3. A trace reaching a different tag or
    with one operand out of place fails. The induction is in report 580.
    """
    num = c(n)
    p = n//2
    first = (num, (D, K))
    second = tree(1, n, R)
    t = app(num, S, first, K, second, Z)
    phase = (S, K, Z, I, M)
    args = [x for i in range(3, n+1) for x in (str(i), phase[i % 5])]
    if n == 10:
        args[4] = tree(4, n, (D, S))
        expected = "9", 3
    elif n % 4 in (1, 2):
        expected = "4", 2*n-7
    elif n % 4 == 0:
        j = (p+4)//2
        expected = str(j+1), 2*n-2*j-1 + (n % 20 == 0)
    else:
        j = (p+7)//2
        expected = str(j), 3*n-2*j+1
    assert head(t, *args, limit=500000) == expected


def selectors():
    # The unexpanded tree on compiler inputs. A selected S phase receives
    # a nonempty stack. Its eventual trap is independent of that suffix.
    phase = (K, Z, I, M, S)
    for n in range(9, 126, 5):
        j = (n+3)//2 if n % 2 else n//2+1
        args = [x for i in range(2, n+1) for x in (str(i), phase[i % 5])]
        t = app(c(n), K, (c(n), R), Z, *args)
        if n % 2:
            assert head(t, limit=20000) == (str(j), 3*n-2*j+1)
            assert left((D, Z), j-3) == M
        else:
            assert head(t, limit=20000) == (str(j+2), 2*n-2*j-3)
            assert left((D, K), j-3) == M
    # Both kinds of S phase. Verify the destination as well as the stack.
    for n in range(10, 126, 5):
        marked_s(n)
        if n % 20 == 15:
            j = (n//2+7)//2
            assert left((D, Z), j-1) == K and left((D, Z), j-2) == Z
            local = app(c(n), K, (c(n), R), *(["x"]*(2*j-3)))
            assert nf(many(local, R, n)) == I
            assert left((D, M), j-1) == M
        if n % 20 == 0:
            j = (n//2+4)//2
            assert left((D, I), j-5) == B
    for n in range(14, 126, 10):
        marked_s(n)
        if n % 20 == 4:
            j = (n//2+4)//2
            assert left((D, M), j-2) == M
    # Exceptional input. The ninth seed is still L N, outside the cycle.
    y = left(c(10))
    assert flow(app((D, y), S, K, S, K), 1) == 2012


def stream():
    assert left(P) == J and left(J) == nf((S, S))
    assert nf(app(J, "t", "u")) == ("t", "t")
    assert nf((J, (K, "t"))) == nf((K, "t"))
    assert nf(many(P, P, 8)) == nf(many(P, P, 12))
    p12 = nf(many(P, P, 11))
    assert nf(app(p12, *"abcde")) == app("a", B, "b", "c", ("d", "e"))
    assert left((D, J)) == lam(1, (0, 0))
    assert nf(app(D, "j", (D, "j"))) == ("j", "j")
    assert lc.subst(J[0], J) == ((J, J),)
    assert nf(app(S, S, "f", J, "u")) == ("u", "u")
    # Keep the entire argument order through N B, reaching the marked
    # sibling A3. This includes all outer operands, here left arbitrary.
    for n in (20, 40, 60):
        assert nf(many(P, P, 2*n-1)) == p12
        args = [B, p12, B, "a3", B, "a4", B, "a5"]
        args += [str(i) for i in range(8, n+1)]
        t = app(c(n), B, (c(n), P), *args)
        expected = many(app("a3", (B, B), "a4", (B, "a5"), *args[8:]), B, n)
        assert nf(t) == nf(expected)


def checks():
    small()
    traps()
    selectors()
    stream()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    checks()
    print("Reverse 79-bit tree. Small roots, two variable jumps, four traps and stream checked.")
