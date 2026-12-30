"""Fixed-point family. Recheck note 599 including the delayed K counter."""
import csv
from functools import cache
from pathlib import Path

import blc
from atlas import numeral
from blocks_bound import named
from ranges import program
from shortlist35 import nf, literal

BODIES = {
    10177271: r"\m\a.m (m a m m)",
    10179541: r"\m\a.a m a (m I)",
    10179720: r"\m\a.m (a m) (\b\c.a)",
    10179790: r"\m\a.m a m (m m)",
    10179925: r"\m\a.a (\b.b a) (a m)",
    10180350: r"\m\a.a m (\b.a) (\b.m)",
    10181559: r"\m\a.a m (\b\c.a) m",
    10181693: r"\m\a.m a m m m",
    10183816: r"\m.m (\a.m (m I a))",
    10305038: r"\m\a.a m (\b.b a)",
    10305040: r"\m\a.a m (a (\b.a))",
    10313077: r"\m\a.m (a (\b.b a))",
}


def source(rank):
    root = (r"\x.x (x x)" if rank in (10305038, 10305040) else
            r"\x.x x x" if rank == 10313077 else "D")
    return named(root), named(BODIES[rank])


def hit(rank, n):
    """Literal index, None for no score, 'recurrence' for note 599 arithmetic."""
    if rank not in BODIES or n < 0:
        raise ValueError((rank, n))
    if rank == 10179720 and n in (0, 4, 11):
        return n
    if rank == 10180350 and n in (0, 3):
        return n
    if rank == 10305040 and n == 1:
        return n
    if rank == 10179925 and n >= 2:
        return "recurrence"


def wrap(b, d=1):
    return b[0], b[1] + d


M = (-1, 0)
TARGET = (7, 0), (7, 7)


class Return(Exception):
    pass


def diagonal(d, limit=120):
    """Find a divergent diagonal using only Y levels, uniformly in M."""
    if d < 2:
        raise ValueError(d)

    @cache
    def act(a, b):
        i, k = a
        if k:
            return i, k-1
        if i >= 2*d+2 and b == (i, 2*i-2*d-3):
            raise Return
        if i <= d+1:
            try:
                for j in range(i-1, 0, -1):
                    b = act(b, (j, 0))
            except Return:
                if i < d+1:
                    raise ValueError("non-strict context")
                raise
            return wrap(b, d+1-i)
        v = i-1, 0
        return act(act(v, act(b, v)), wrap(b, d))

    for i in range(d+1, limit+1):
        try:
            act((i, 0), (i, 0))
        except Return:
            return i
        except (ValueError, RecursionError):
            return None


def reduce_x(i, y, n):
    """Index i represents X_i; a positive wrapper count means K^d.

    Every successful call below is a forward reduction. An abort denoting
    divergence propagates only through operators strict at weak head.
    """
    @cache
    def act(a, b):
        if (a, b) == TARGET:
            raise Return
        j, k = a
        if k:
            return j, k-1
        if j == -1:
            if b[1]:
                return b
            if type(b[0]) is int and b[0] > 0:
                return (b[0], n), 0
            raise ValueError("outside the reduction table")
        if type(j) is tuple:
            op, count = j
            if op < 3:
                # The actual short traces with such an operator are finite.
                # Any cycle found under a non-strict context is inadmissible.
                try:
                    for _ in range(count):
                        b = act((op, 0), b)
                except Return:
                    raise ValueError("non-strict iteration")
            else:
                for _ in range(count):
                    b = act((op, 0), b)
            return b
        if j == 0:
            return M
        if j == 1:
            return wrap(b, 2)
        if j == 2:
            try:
                return wrap(act(b, (1, 0)))
            except Return:
                raise ValueError("non-strict wrapper")
        if j == 3:
            return act(act(b, (2, 0)), (1, 0))
        v = j-1, 0
        return act(act(v, act(b, v)), wrap(b, 2))

    try:
        return act((i, 0), y)
    except Return:
        return "cycle"


def counter_checks():
    for d, h in [(2, 12), (4, 16), (9, 29), (10, 28), (15, 65), (19, 78), (25, 101)]:
        assert diagonal(d) == h
    assert diagonal(2, 11) is None
    v = (11, 0)
    for _ in range(17):
        v = reduce_x(12, v, 17)
    assert v == (10, 2)
    for i, j, v in [(11, 10, (10, 2)), (12, 11, (10, 2)), (10, 8, (7, 8))]:
        assert reduce_x(i, (j, 0), 16) == v
    assert reduce_x(8, (7, 8), 16) == "cycle"
    assert reduce_x(11, (10, 2), 16) == "cycle"
    assert reduce_x(12, (12, 0), 16) == "cycle"
    for n, d in enumerate([0, 4, 14, 8, 2, 4, 20, 0, 4, 2, 4, 30], 4):
        assert reduce_x(n, wrap(M, 4), n) == (-1, d)
    for n in range(16, 25):
        assert reduce_x(n, wrap(M, 4), n) == "cycle"


def check():
    rows = {}
    for filename in ("open", "total36"):
        with (Path(__file__).parent / "results/round597" / (filename + ".csv")).open() as f:
            for r in csv.DictReader(f):
                if r["bits"] == "36":
                    rows[int(r["rank"])] = r["program"]
    for k in BODIES:
        f = source(k)
        assert blc.encode(f) == program(36, k) == rows[k]
        end = {10179720: 7, 10179541: 7, 10180350: 7, 10181559: 7,
               10179790: 0, 10183816: 0, 10305038: 3, 10305040: 3}.get(k, 2)
        for n in range(end):
            assert literal(nf((f, numeral(n)))) == hit(k, n), (k, n)
        print(k, rows[k], end, "small inputs")
    counter_checks()
    print("Fixed-point source and wrapper checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("replay needs assertions")
    check()
