"""Report 578. Finite reductions and flow proofs for the 79-bit branch."""
import blc
import tree570 as tr
from front562 import flow
from observe565 import head

lc = tr.lc
app, lam, nf, c = lc.app, lc.lam, lc.nf, lc.church
K, S, D, Z, M, I = tr.K, tr.S, tr.D, tr.Z, tr.M, tr.I
STEP = lam(2, app(1, app(0, S, K), 0, (1, lam(1, (0, 1)))))
SOURCE = lam(1, app(0, STEP, 0, 0))
BITS = "0001010110000001010111001011000000001011110100111010000011010011100001101101010"
B = lam(3, (2, (1, 0)))
W = lam(1, (0, (1,)))
A = lam(1, app(0, (1,), 0))
C = c(1)
J = lam(2, (1, 1))


def left(x, i=1):
    return nf(tr.walk("0"*i, x))


def tree(h, n, x):
    if not h:
        return c(n), x
    return app(tree(h-1, n, app(x, S, K)), x, tree(h-1, n, (D, x)))


def small():
    assert len(BITS) == 79 and blc.parse(BITS) == SOURCE
    assert nf(app(STEP, "g", "x")) == app(
        "g", app("x", S, K), "x", ("g", nf((D, "x"))))
    for n, value in enumerate([I, nf((D, C)), c(4)]):
        assert nf((SOURCE, c(n))) == nf(tree(n, n, c(n))) == value
    assert head((SOURCE, c(4))) == ("lambda", 0)
    assert flow((tree(4, 4, c(4)), "α"), 4) == 838
    for n, events in [(5, 1372), (6, 579)]:
        assert flow(tree(n, n, c(n)), 3) == events


def three():
    n = c(3)
    t = lam(2, (0, (1, 0)))
    r = lam(1, (0, (0, (0, (1,)))))
    u = lam(1, app(0, n, (1,)))
    d = D, t
    v = D, (D, n)
    assert left(n) == t and left(t) == nf((K, Z)) and left(n, 3) == I
    assert nf(app(n, I, (K, Z), "r1", t, "r2", n, "r3")) == app("r2", n, "r3")
    assert left(d) == I
    assert nf(tree(1, 3, d)) == nf(app(t, d, d, d)) == nf((t, (t, (t, t))))
    # Keep the term in the numeral position free. Distinguishes T N from T K.
    a = "a"
    assert nf(app(t, d, d, d, a)) == nf((a, (a, (a, (t, a)))))
    assert nf(app(t, n, a)) == nf((a, (n, a)))
    assert nf(app(n, (n, (n, "f")), a)) == nf(app(c(27), "f", a))
    assert left((D, n)) == r and left(r) == S
    assert nf(app(n, S, r, (n, (D, r)), (D, n))) == c(27)
    assert left(v) == u
    assert nf(app(v, n, "z")) == app("z", n, n, n)
    assert nf(app((K, v), n, n, "z")) == nf(app(n, (D, n), "z"))
    assert nf(app(n, (D, n), a)) == app(a, n, n, n)
    assert nf((n, n)) == c(27)
    assert nf(app(u, (K, "H"))) == nf(app("H", (K, (K, "H"))))
    assert nf(app(c(27), (K, "H"))) == nf((K, "H"))
    assert nf(app(t, n, (K, "H"))) == "H"
    for p in (1, 2, 3):
        for q in (1, 2, 3):
            assert nf((c(p), c(q))) == c(q**p)
        assert nf(app(c(p), (K, "z"))) == nf((K, "z"))
    assert nf(app(t, n, c(2))) == c(64)


def traps():
    assert left((D, M)) == A and left(A) == C and left(C) == Z
    assert nf((A, (D, M))) == nf((M, M))
    assert nf(app(M, M, "u")) == app("u", M, "u")
    assert flow((A, (M, M)), 2) and flow((A, A), 2)
    assert flow((left((D, A)), (D, A)), 2)
    assert nf((A, C)) == C and nf((C, C)) == C
    assert nf(app(M, I, I)) == I
    assert flow(app(S, M, M, M), 2)
    # Two finite base cases for the arbitrary S run.
    a, b = (S, (M, S)), (M, (M, S))
    for j, events in [(3, 510), (4, 492)]:
        assert flow(app(S, *([S]*(j-1)), a, b), 1) == events
    z = "z"
    assert nf(app(S, S, "p", a, b)) == nf(app(a, b, app("p", a, b)))
    assert nf(app(a, b, z)) == nf(app(z, (b, z), (S, (b, z))))


def composition():
    assert left((D, I)) == W and left(W) == left(B) == B
    assert nf((W, W)) == W and nf((W, (D, I))) == nf((D, I))
    d = D, (D, I)
    assert nf((left(d), d)) == nf(d)
    assert nf(app((D, I), d)) == nf((D, I))
    assert left((D, B)) == J
    assert nf((J, (D, B))) == nf((K, (B, B)))
    assert nf((J, (K, (B, B)))) == nf((K, (B, B)))
    assert left(J) == nf((S, S))
    assert nf(app(S, S, "f", "a", "b")) == app("a", "b", app("f", "a", "b"))
    # J J exposes infinitely many lambdas. Stop before unfolding it.
    assert nf(app(B, B, "x", "x", "x", "x")) == app("x", "x", ("x", "x"))
    power = lambda k: app(*([B]*k))
    assert nf(power(6)) == nf(power(10))
    for k in (7, 9):
        val = nf(app(power(k), (B, B), B, "r", "u", "v", "w", "x", "y"))
        expected = (app("r", "u", "v", app("w", "x", "y")) if k == 7
                    else app("r", app("u", app("v", "w"), "x"), "y"))
        assert val == expected
    for n in (6, 7, 8):
        args = [f"v{i}" for i in range(n+1)]
        assert nf(app(c(n), B, "f", *args)) == ("f", app(*args))
        assert nf(app(c(n), B, W, (c(n), (D, W)), (D, I),
                      tree(1, n, d), "r", *args[4:])) == nf((W, app("r", I, *args[4:])))


def jumps():
    # Keep every unopened right subtree distinct. Test its identity *and*
    # its complete new stack. Folded heights need only the five-cycle.
    cycle = (I, Z, K, S, M)
    for i, t in enumerate(cycle):
        assert left(t) == cycle[(i+1) % 5]
    for n in range(9, 75, 5):
        j = (n+3)//2 if n % 2 else n//2 + 2
        q = lambda i: cycle[(n-i-2) % 5]
        rs = [f"r{i}" for i in range(n+1)]
        last = j if n % 2 else j+1
        args = [v for i in range(1, last+1) for v in (q(i), rs[i])]
        tail = [] if n % 2 else [rs[j+1], (q(j+1), rs[j+1])]
        assert nf(app(c(n), K, *args)) == nf(app(rs[j], *tail))
        assert left((D, q(j)), j-3) == M
    # Channel n = 0 mod 5. Verify the last stack index, including parity.
    for n in range(10, 105, 5):
        num = c(n)
        if n <= 15:
            expected = I if n % 2 == 0 else (K, K)
            assert nf(app(num, S, K, (num, (D, K)), Z)) == nf(expected)
        if n % 2 and n % 3 != 2:
            continue
        j = (n+5)//2 if n % 2 else n//2+2
        y = S if n % 2 else Z
        assert left((D, y), j-2) == Z
        assert left((D, y), j-1) == K
        start = 6 if n % 2 else 5
        args = [str(i) for i in range(start, 2*j+1)]
        assert nf(app(tree(1, n, (D, Z)), *args)) == (str(2*j), Z)
        if n % 2:
            assert left((D, (D, S)), j-4) == M
        stack = [str(i) for i in range(2, 2*j-1)]
        extra = [Z, K if n % 2 else I, "r"]
        val = nf(app(num, K, Z, *stack, *extra))
        assert val == (app(str(2*j-2), *extra) if n % 2 else "r")


def checks():
    small()
    three()
    traps()
    composition()
    jumps()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    checks()
    print("79-bit jump, n=3 arithmetic, flow proofs, composition and all five residues checked.")
