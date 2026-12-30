"""Report 589. Two divergent residue classes of the 90-bit enumerator."""
import root575
from branch578 import D, I, K, M, S, Z, app, c, flow, lc, nf
from tree570 import walk


def zero():
    # The first sixteen leaves when the depth-four prefix seed is M.
    x = [walk(f"{i:04b}", M) for i in range(16)]
    assert list(map(nf, x[:4])) == list(map(nf, (S, (D, K), K, (D, (D, Z)))))
    a, b = nf(x[2]), nf(x[3])
    for _ in range(10):
        a, b = b, nf((a, b))
    assert a == Z and nf(app(x[1], a, b)) == I
    assert b == nf((a, b)) == I
    assert nf(app(x[1], I, I)) == Z
    for t in (I, Z):
        for u in x[4:15]:
            t = nf((t, u))
        assert flow((t, x[15]), 0) == 184


def one():
    assert nf(app(M, "q", "x")) == app("q", "x", "q")
    assert nf(app(D, S, "x")) == ("x", S)
    assert nf(app(D, K, S, K)) == I
    assert nf(walk("00", c(5))) == Z
    assert [nf(walk(f"{i:03b}", Z)) for i in range(3)] == [M, nf((D, S)), I]
    # Integers are Q_j, the unary appenders. Top of stack on the right.
    t, stack = "S", [2, 1, 0]
    for _ in range(114):
        if t == "S":
            t, b, u = stack.pop(), stack.pop(), stack.pop()
            stack.extend([(b, u), u])
        elif type(t) is tuple:
            t, b = t
            stack.append(b)
        else:
            t, j = stack.pop(), t
            stack.extend([*range(j-1, -1, -1), "S"])
    for u in (t, stack[-1], stack[-2]):
        assert type(u) is tuple and type(u[0]) is tuple
    assert not root575.saturate()((2, 2, 2))


def boundary():
    for n in (0, 1, 6):
        t = num = c(n)
        for i in range(24 if n == 6 else 2**n):
            t = t, walk(f"{i:0{n}b}" if n else "", num)
            if i <= 20:
                t = nf(t)
            elif i < 23:
                t = lc.head(t)
        if n == 6:
            assert flow(t, 3) == 535
        else:
            assert t == I


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    zero()
    one()
    boundary()
    print("U90 residues 0,1. Prefix traps and all boundary cases passed.")
