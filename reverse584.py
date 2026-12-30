"""Finite beta checks for the programmable tail of the reverse jump."""
from reverse580 import STEP, D, I, K, Z, app, blc, c, head, lam, left, nf


def cell(y, u):
    """E(y,u) for closed terms or free atom names."""
    return lam(2, app(0, y, u))


W = lam(3, app(0, 2, Z))
Q = nf((W, K))
DELTA = ((0, 0),)
OMEGA = DELTA, DELTA
# lambda n p.n G n (lambda a b.b (n W K b b) p)
SOURCE = lam(2, app(1, STEP, 1, lam(2, app(0, app(3, W, K, 0, 0), 2))))
BITS = ("0000010101110000001010111001011000000001011110100111010000011001110000"
        "11011010110000001011001010101111100000000101101110000010000011010101110")


def controller(s):
    # A(s) r q = q I Z s
    return lam(2, app(0, I, Z, s))


def transition(f):
    return lam(3, app(0, I, Z, (f, 2)))


def boot(n):
    assert n >= 4 and n % 2 == 0
    j = n // 2 + 1
    return j + (1 if n % 4 == 0 else 2)


def stack(n, us, bad=False):
    """Cut after expanding the left edge. r1 is real, other siblings arbitrary."""
    k = boot(n)
    assert len(us) == n - k + 1
    qs = [K]
    for i in range(1, n+1):
        qs.append(cell(qs[-1], Z if i < k else us[i-k]))
    num = c(n)
    args = [num, K, (num, (D, qs[1])), qs[1]]
    for i in range(2, n+1):
        args.extend([OMEGA if bad else f"r{i}", qs[i]])
    return app(*args)


def checks():
    assert len(BITS) == 141 and blc.parse(BITS) == SOURCE
    assert left(cell("y", "u")) == "y"
    assert nf(app(cell("y", "u"), "r", Z)) == "u"
    assert nf(app(W, "t", Q, Q)) == Z
    assert nf(app(Z, Q, Q)) == Q
    assert nf(app(Q, Q, Q)) == Z
    assert nf(app(controller("s"), OMEGA, cell("t", transition("f")))) == controller(("f", "s"))
    for n in range(4, 66, 2):
        assert head(SOURCE, c(n), "P", limit=1_000_000) == ("P", 0)
        k = boot(n)
        assert k == 2*(n//4) + (2 if n % 4 == 0 else 4)
        assert n-k == 2*(n//4-1)
        # Uniform and distinct payloads, with all r_i except r1 replaced.
        assert nf(stack(n, [Z]*(n-k)+["P"], True)) == "P"
        assert nf(stack(n, ["u"]*(n-k+1))) == nf(app("u", *[
            part for i in range(k+1, n+1) for part in
            (f"r{i}", build_cell(i, k))]))
        d = n-k
        if d:
            us = [controller("s")]+[transition(f"f{i}") for i in range(1,d)]+["P"]
            want = "s"
            for i in range(1, d):
                want = f"f{i}", want
            assert nf(stack(n, us, True)) == ("P", want)


def build_cell(i, k):
    term = K
    for j in range(1, i+1):
        term = cell(term, Z if j < k else "u")
    return term


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    checks()
    print("Reverse jump: literal 141-bit relay, marked stacks and state transitions passed.")
