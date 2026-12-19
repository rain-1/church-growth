"""The nondivisor test for two outer clocks. See note 92."""

from fractions import Fraction
from math import lcm

from arithmetic import KM, M, P, R, it
from delay40 import period
from families40 import factors
from symbolic import app, lam

X = it(R, KM)
SQUARE = ((it((M, X), KM), M),)
POWER = ((it(X, KM, P), M),)


def numeric(n, r=2, s=0):
    """For n>=2, the outer repetition count is n^(r+s*n)."""
    if n < 2 or min(r, s) < 0 or not r + s:
        raise ValueError
    t = period(n, n)
    # A reset to a nonzero predecessor of M can occur only at
    # period two or three on the diagonal in height.
    d = (1 - pow(n, r + s * n, t)) % t
    if d != 1 or n == 2:
        return d in (0, 1, 2)
    m = 2
    while not (n - 2) % m:
        m += 1
    return (n - 2) % m != m - 1


def witness(f, limit=500):
    if not (lam(f) and app(f[0]) and f[0][1] == M):
        return
    y = f[0][0]
    if not (app(y) and y[1] == KM):
        return
    ns, op = factors(y[0])
    if not ns or op != X or any(a not in (M, P) for a in ns):
        return
    for n in range(2, limit + 1):
        if not numeric(n, ns.count(M), ns.count(P)):
            return n


def bounds(cut):
    """Density bounds for square failures and positive-input disagreements."""
    total = gap = Fraction(0)
    old = 1
    for m in range(2, cut + 1):
        new = lcm(old, m)
        for j in range(1, new // old):
            n = j * old + 2
            # For m=2 take an odd representative. For m>2 the
            # square test and the gap depend only on n modulo new.
            if not numeric(n):
                total += Fraction(1, new)
            t = period(n, n)
            if t >= 8 and t & (t - 1) == 0:
                gap += Fraction(1, new)
        old = new
    return (total, total + Fraction(1, old)), (gap, gap + Fraction(1, old))
