"""Finite tests of the pair recurrence in report 672."""
import csv
from functools import cache
from pathlib import Path

import blc
from blocks_bound import named

Q = named(r"(\x.x x) (\t\a.t (t a) t)")
REV = named(r"\m.m (\a.a (\b\c.c b) a) m")


def repeat(f, n, x):
    for _ in range(n):
        x = f(x)
    return x


def trial(cycle, limit=61):
    # Replace b -> n*b in the level-zero operator by a finite transition.
    counts = (1,) + cycle
    nxt = dict(zip(counts, cycle + cycle[:1]))
    def m(b):
        return nxt[nxt[b]]

    def p(a):
        return repeat(nxt.__getitem__, a, 1)

    @cache
    def act(i, j, b):
        if not i:
            return j, nxt[b]
        h, a = act(i-1, *act(i-1, j, b))
        return repeat(lambda s: act(h, *s), a, (i-1, 1))

    for i in range(1, limit+1):
        for j in range(limit+1):
            tag = (j-1 if j and j % 2 == 0 else 0) if i == 1 else (0 if i % 2 else i-1)
            for x in counts:
                assert act(i, j, x)[0] == tag

    def g(b):
        return p(m(b))

    def third(q):
        y = p(q)
        a = p(g(repeat(g, m(y), 1)))
        return repeat(lambda s: act(1, *s), a, (2, 1))[1]

    u = {q: third(q) for q in counts}
    for i in range(3, limit+1, 2):
        def low(b):
            return u[g(g(b))]

        def high(b):
            return repeat(low, m(b), 1)

        def even(v):
            return p(low(u[g(high(v))]))

        for x in counts:
            assert act(i, 0, x) == (0, low(x))
            assert act(i+1, i, x) == (i, even(x))
            for j in range(limit+1):
                tag, q = act(1, *act(1, j, x))
                assert tag == 0 and act(i, j, x) == (0, u[q])
        if i == limit:
            break
        w = repeat(even, m(1)-1, p(low(low(1))))
        e = u[high(w)]
        assert act(i, i+1, 1) == (0, e)
        u = {q: repeat(low, even(p(low(u[q])))-1, e) for q in counts}


if __name__ == "__main__":
    with Path("results/size670/rivals.csv").open() as f:
        rows = [blc.parse(r["program"]) for r in csv.DictReader(f) if r["bits"] == "31"]
    assert len(rows) == 25 and rows[12] == REV and rows[24] == Q
    for cycle in ((4, 5, 6), (9, 8, 11, 5), (5, 7, 9, 11, 13)):
        trial(cycle)
    print("Both encodings and paired levels through 61 on three surrogate machines passed.")
