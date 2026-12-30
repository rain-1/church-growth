"""Report 588. Finite reductions for the 90-bit enumerator in residues 2,3."""
import blc
import fold552
from tree570 import D, I, K, M, S, Z, app, flow, lam, lc, nf, walk


def A(i):
    # A_i x = x (K x) x followed by i more copies of (K x).
    return lam(1, app(0, (1,), 0, *([(1,)]*i)))


def phase(r, i):
    """Use exactly d leading-free path bits, with the cycle at their start."""
    d = i.bit_length()
    seed = (S, M, I, Z, K)[(r-d) % 5]
    return walk(bin(i)[2:], seed)


def prefix(r, end):
    t = I
    for i in range(r-1, end+1):
        t = nf((t, phase(r, i)))
    return t


def literal(n, end):
    N = lc.church(n)
    t = N
    for i in range(end+1):
        t = nf((t, walk(f"{i:0{n}b}", N)))
    return t


def checks():
    G = lam(3, app(2, app(2, 1, app(0, S, K)), lam(1, (0, 1))))
    assert len(fold552.BITS) == 90
    assert blc.parse(fold552.BITS) == lam(1, app(0, G, I, 0, 0))
    cycle = (I, Z, K, S, M, I)
    for x, y in zip(cycle, cycle[1:]):
        assert nf(walk("0", x)) == y

    # Residue two. The prefix reduces all the way to A_1.
    Y = lam(1, app(0, A(0), (1,)))
    F = lam(3, app(2, (3,), 0, (1, 0)))
    assert prefix(2, 42) == nf(lam(1, app(0, F, (A(2), 0))))
    w = D, (D, A(1))
    assert nf(phase(2, 43)) == nf(w) and nf(phase(2, 44)) == K
    assert nf(app(w, F, "z", "d")) == app("d", A(1), ("z", "d"))
    assert nf(app(prefix(2, 42), phase(2, 43), phase(2, 44))) == A(1)
    assert nf(phase(2, 45)) == nf((D, Y))

    # Residue three. Check the prefix and an open equation for the last step.
    R = lam(4, app(3, 2, 0, (1, 0)))
    u = app(1, (R, 1), 0)
    T = lam(2, app(1, (K, (R, 1)), u, (0, u)))
    assert prefix(3, 84) == nf(T)
    assert nf(phase(3, 85)) == nf((D, A(2)))
    a = D, "v"
    u = app(a, (R, a), "b")
    assert nf(app(T, a, "b", "c")) == nf(
        app("v", "v", "v", ("b", "v"), "c", app("b", u, "c")))

    # The first member of each large residue falls one bit short of the cycle.
    for n, end, events in [(7, 36, 906), (8, 62, 1224)]:
        t = literal(n, end)
        a, b = [walk(f"{i:0{n}b}", lc.church(n)) for i in (end+1, end+2)]
        assert flow((lc.head((t, a)), b), 4) == events
    assert literal(2, 3) == lc.church(4)
    v = nf((D, (D, lc.church(3))))
    assert literal(3, 7) == lam(1, app(0, v, v, v))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    checks()
    print("U90 residues 2,3: both finite prefixes and all four boundary inputs passed.")
