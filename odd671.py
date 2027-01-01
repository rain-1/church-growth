"""Finite surrogate tests for report 671. No inference from bounded counts."""
from functools import cache

import blc
from blocks_bound import named
from knots664 import RIVAL, check

TROMP = "00010101100000010110110101010"


def repeat(f, k, x):
    for _ in range(k):
        x = f(x)
    return x


def trial(n, cycle):
    # Replace multiplication of a count by n with a finite transition.
    # All positive powers still have large odd representatives.
    nxt = dict(zip((1,) + cycle, cycle + cycle[:1]))

    def power(k):
        return repeat(nxt.__getitem__, k, 1)

    @cache
    def step(i, state):
        """One X_i, by (1) of 664. No shortcuts from the paired formulas."""
        j, b = state
        if not i:
            return j, nxt[b]
        v = run(j, b*n, (0, 1))
        for t in range(1, i):
            v = append(v, t)
        return v

    @cache
    def run(i, a, state):
        return repeat(lambda s: step(i, s), a, state)

    def append(state, t):
        i, a = state
        return run(i, a, (t, 1))

    def tail(i, start, state):
        for j in range(start, i):
            state = append(state, j)
        assert state[0] == 0
        return state[1]

    def base(start):
        return {x: tail(7, start, (0, x)) for x in cycle}

    c = repeat(lambda b: power(n*b), n, 1)
    r, s = base(1), base(2)
    for i in range(7, n+1, 2):
        def low(b):
            return r[power(n*b)]

        def suffix(b):
            return s[repeat(low, b-1, r[c])]

        for b in (1,) + cycle:
            assert step(i, (0, b)) == (0, low(b))
            assert suffix(b) == tail(i, 2, run(i, b, (1, 1)))
        if i == n:
            break

        def high(b):
            return power(r[repeat(low, n*b, 1)])

        w = repeat(high, n-1, power(low(1)))
        assert run(i+1, n, (0, 1)) == (i, w)
        e = suffix(w)
        assert step(i, (i+1, 1)) == (0, e)

        def extend(table):
            return {x: repeat(low, power(y)-1, e) for x, y in table.items()}

        r, s = extend(r), extend(s)
        for x in cycle:
            assert r[x] == tail(i+2, 1, (0, x))
            assert s[x] == tail(i+2, 2, (0, x))


if __name__ == "__main__":
    assert blc.encode(named(r"\n.n (\f\x.x f x) n n")) == TROMP
    assert blc.encode(named(r"(\x.x (x x)) (\t\a.t a t)")) == RIVAL
    check()
    for n in range(9, 32, 2):
        for cycle in ((5, 7, 9), (9, 7, 13, 11), (11, 5, 13, 7, 9)):
            trial(n, cycle)
    print("Both encodings and 664 tag tests passed.")
    print("36 finite surrogate machines agreed through odd base 31.")
