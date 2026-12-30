"""Report 585. Sparse answers for every fixed leaf controller.

No fuel limit certifies divergence. We replay the flow proof, then use
free markers to detect exactly which impossible argument is demanded.
"""
from observe565 import head
from search582 import STEP, K, S, app, c, lam, nf, odd_operand, local


def program(leaf):
    """The Fibonacci step with a fixed, closed leaf operator."""
    return lam(1, app(0, STEP, leaf, 0))


def leaf_for(j, target):
    """A fixed leaf for one requested hit at 6*j+2. Linear spelling."""
    if j < 1:
        raise ValueError("j must be positive")
    return lam(9*j+3, target)


def fib(i, a, b):
    for _ in range(i):
        a, b = b, (a, b)
    return a


def exposure(n, m, height):
    """The first index forced on m, given a head at input n.

    Outside the range where all candidate indices are divergent, return None.
    """
    if n < 12 or n % 2 or m <= n or (m-n) % 6 or height < 1:
        raise ValueError("expected even n >= 12, m=n+6i, positive height")
    p, extra = n//2, m-n
    if extra > p or p+height+1 > extra+m//2:
        return None
    return p+1-extra, p+height+1-extra


def verify():
    odd_operand()
    local()
    for i in range(13):
        assert nf(app(c(i), S, K, "a", "b")) == fib(i, "a", "b")
    for p in range(1, 13):
        assert fib(2*p, "a", "b") == app("a", *[
            fib(i, "a", "b") for i in range(1, 2*p, 2)])
    for n in range(12, 121, 2):
        for m in range(n+6, 3*n//2+1, 6):
            # For each possible exposed argument the open reduction
            # selects a divergent marker. None of the earlier slots matters.
            lo, hi = exposure(n, m, 8)
            assert 1 <= lo <= hi <= m//2
            args = ["tree"]*(m-n) + [f"B{i+1}" for i in range(m//2)]
            for i in range(9):
                a = lam(n//2+9, 8-i)
                assert head(a, *args) == (f"B{lo+i}", len(args)-n//2-9)
    for j in range(2, 9):
        n = 6*j+2
        # The unexpanded source itself reaches the requested free marker
        # at inputs through twenty, with 9(j-i) extra arguments.
        source = program(leaf_for(j, "P"))
        for i in range(1, min(3, j)+1):
            t = source, c(6*i+2)
            args = ["discard"]*(9*(j-i))
            assert head(t, *args, limit=500000) == ("P", 0)
            if args:
                assert head(t, *args[1:], limit=500000) == ("lambda", 0)
        # A numeral after the extra six-argument blocks forces the second
        # fresh argument (if zero) or first (if positive) after W's input.
        forced = []
        for m in range(n+6, 3*n//2+1, 6):
            lo, hi = exposure(n, m, 2)
            args = ["tree"]*(m-n) + [f"B{i+1}" for i in range(m//2)]
            for k in (0, 1, 3):
                t = lam(9*j+2, c(k))
                assert head(t, *(["old"]*(6*j)+args))[0] == f"B{hi if k == 0 else lo+1}"
            forced.append(m)
        print(f"Target at {n}, no weak head forced for numeral targets at {forced}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    verify()
