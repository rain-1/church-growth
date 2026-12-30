"""Report 556. Symbolic prefix reduction of the K/S stack machines."""
from functools import lru_cache
from importlib import import_module

check = import_module("paper.93.check")
app, lam = check.app, check.lam
K, S, I = check.K, check.S, check.I


def source(r):
    # Literal right operation λa b. x b (a b) has x at index two.
    right = lam(2, app(2, 0, (1, 0)))
    left = lam(r, r)
    step = lam(3, app(2, app(2, 1, left), right))
    return lam(1, app(0, step, I, 0, 0))


def leading(n, i):
    return n - ((1 << n) - 1 - i).bit_length()


def jump(r, n, j, i):
    """Return one exact transition, refusing unsafe or exhausted states."""
    a = i + (j % 2)
    d = r * (n-a.bit_count()) - j//2
    if i < 0 or i+1 >= 1 << n or d < 1 or i+1+d > 1 << n:
        raise ValueError("outside the skip rule")
    return leading(n, a), i+1+d


def synchronize():
    """Finite core of the three exact exit lemmas in report 556."""
    for delta, threshold, outcomes in ((1, 925, {-2}), (0, 37, {-3, -2, -1}), (-1, 117, {0})):
        exits = []
        for d in range(1024):
            step = delta + 3*d.bit_count()
            if step < 2:
                target = d
            elif step > d:
                target = d-step
            else:
                target = exits[d-step]
            exits.append(target)
        assert set(exits[threshold:]) == outcomes
        assert exits[threshold-1] not in outcomes
        assert 1024-4-3*11 >= threshold
        print("delta", delta, "from", threshold, "exits", sorted(outcomes))


def inspect(n, fast):
    """Run the actual skip rule, through both exceptional positions."""
    if n < 20:
        raise ValueError("the proof starts at 20")

    @lru_cache(None)
    def cross(width, delta, x):
        """For x < 2^width, advance by delta + 3*(width-popcount(x)).
        A negative final offset means blocked inside this block.
        """
        size = 1 << width
        if x >= size:
            return x-size, 0
        if width == 0:
            return (delta-1, 1) if delta >= 2 else (-1, 0)
        x, m = cross(width-1, delta+3, x)
        if x < 0:
            return x-size//2, m
        x, k = cross(width-1, delta, x)
        return x, m+k

    def advance(j, i):
        steps = 0
        while True:
            e = j % 2
            a = i+e
            k = leading(n, a)
            if fast and j == k:
                width = n-k-1
                start = (1 << n)-(2 << width)
                offset, count = cross(width, 4-j//2, a-start)
                i = start+(1 << width)+offset-e
                steps += count
                if offset < 0:
                    return j, i, steps
            elif 3*(n-a.bit_count()) <= j//2:
                return j, i, steps
            else:
                j, i = jump(3, n, j, i)
                steps += 1

    j, i, first = advance(0, 0)
    assert (j, i) == (10, (1 << n)-(1 << (n-11))-1)
    h = 3*(n-11)
    j, i, last = advance(11, i+h-8)
    assert (j, i) == (11, (1 << n)-(1 << (n-12))-2)
    cross.cache_clear()
    return first, last


def lift(op, t, count):
    for _ in range(count):
        t = op, t
    return t


def test_beta():
    nf = check.nf
    bits = check.blc(source(3))
    assert len(bits) == 77
    print(len(bits), bits)
    for n in range(2, 7):
        c = check.church(n)
        for i in range(1 << n):
            k = leading(n, i)
            h = 3*(n-i.bit_count())
            t = "x"
            for digit in format(i, f"0{n}b"):
                t = lift(K, t, 3) if digit == "0" else (S, t)
            assert nf(t) == nf(lift(K, lift(S, "x", k), h))
        for j in range(12):
            for h in range(j//2+1, j//2+4):
                leaves = [lift(K, "X", h), lift(K, "Y", h)]
                tail = [f"a{b}" for b in range(h+2)]
                term = app(lift(S, c, j), *leaves, *tail)
                assert nf(term) == app(("X", "Y")[j % 2], *tail[h-j//2-1:])
        t = lift(S, c, 10)
        for h in (11, 14, 27):
            exceptional = app(t, lift(K, t, 3), lift(K, "next", h))
            assert nf(exceptional) == nf(lift(K, "next", h-10))
    # Keep T_11 opaque, to inspect the two Fibonacci expansions.
    t = "T"
    f = [lift(K, t, 6), lift(K, t, 3)]
    g = [lift(K, t, 2), lift(K, t, 1)]
    for row in (f, g):
        while len(row) <= 11:
            row.append((row[-2], row[-1]))
    assert nf(f[11]) == nf(app(t, *g[:2]))
    pure = [None]*4 + [t, (t, t)]
    for j in range(6, 12):
        pure.append((pure[j-2], pure[j-1]))
    assert nf(g[11]) == pure[11]
    check.subst.cache_clear()
    check.shift.cache_clear()


def main():
    test_beta()
    synchronize()
    for n in range(20, 24):
        assert inspect(n, False) == inspect(n, True)
    for n in (20, 32, 64, 128):
        before, after = inspect(n, True)
        print("n", n, "ordinary jumps before and after the exception", before, after)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
