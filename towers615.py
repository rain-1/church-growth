"""The two regenerating towers, report 615. No search-budget verdicts."""
import csv
from functools import cache
from pathlib import Path

import blc
from blocks_bound import named
from coupled37 import table
from odd37 import base, numeral, S
from ranges import program
from symbolic import app, lam

TRIPLE = named(r"\a.a a a")
SOURCES = {
    13762644: named(r"\m.(\a.a a a) (m (\a\b.b m a))"),
    13774143: named(r"\m.m D (m (\a\b.b m a))"),
}


def seed(t, triple=False):
    """T^[a] with n <= a <= (n^n)^2, n the index captured in T."""
    factors = []
    while app(t) and numeral(t[0]):
        factors.append(t[0])
        t = t[1]
    m = base(t)
    return (m is not None and 1 <= len(factors) <= 2
            and (not triple or len(factors) == 1 or all(x == m for x in factors))
            and all(x in (m, (m, m)) for x in factors))


def squaring(t):
    if not (app(t) and numeral(t[0])):
        return False
    while app(t) and numeral(t[0]):
        t = t[1]
    return t == S


def classify(f):
    if not lam(f):
        return
    t = f[0]
    if app(t) and seed(t[1], triple=True) and t[0] in (TRIPLE, (t[1], t[1])):
        return "triple"
    while app(t):
        a, b = t
        if squaring(a) and seed(b):
            return "squares"
        # U U = V_a. Any further diagonal is already fatal.
        if (a == S or a == b) and app(b):
            if (b[0] == b[1] or b[0] == S) and seed(b[1]):
                return "diagonal"
        t = a


def prove(t):
    kind = classify(t)
    if kind:
        return "below-B" if kind == "triple" else "below-L"


def far(q, width=11):
    """Unfold the level recursion, including both modes and the two edges."""
    @cache
    def cell(i, j, bare):
        if i == 0:
            return j
        if j == 0:
            return i-1
        x = cell(j-1, i-1, True)

        def pair(x):
            return cell(j-1, cell(j-1, x, False), False)
        for _ in range((q-1)//2):
            x = pair(x)
        if not bare:
            x = pair(x)
            assert pair(x) == x
        return x

    checked = 0
    try:
        for d in range(2*q+5, 2*q+5+width):
            for h in range(3, width+1):
                for i, j in ((h, h+d), (h+d, h)):
                    if j < 4:
                        continue
                    for bare in (True, False):
                        assert cell(i, j, bare) == j % 2, (q, i, j, bare)
                        checked += 1
        return checked
    finally:
        cell.cache_clear()


def strip(i, j, stop=1):
    """Skip pairs of swaps, stopping at the first exposed base."""
    swaps = min(i, j)-stop
    assert swaps >= 0
    x, y = i-swaps, j-swaps
    return (y, x) if swaps % 2 else (x, y)


def arithmetic(n, a):
    """Check all uses of the gap and parity conditions without giant expansion."""
    q = n**n
    w = a*q
    assert n >= 5 and n <= a <= q*q and a % 2 == n % 2
    assert strip(a, a) == (1, 1)
    assert w-a-2 >= 4
    if n % 2:
        assert w-1-a >= 2*q+5
        assert strip(a, w-2) == (1, w-a-1)
        for v in (w, 3*w, a*q*q):
            assert strip(v, w+v-1) == (1, w)
        assert strip(a, a-1) == (1, 2)
    else:
        assert strip(a, w-2) == (w-a-1, 1)
        assert strip(a, a-1) == (2, 1)
        for j in (3, 5, w+1):
            assert strip(j-1, w+j-2, 2) == (2, w+1)
        # q^3 is a conservative lower bound on n^q at n >= 5.
        for h in (w-3, w*q-3, w*q*q-3):
            assert table(q, q**3, (h-1)//2, (h+w-1)//2) == 0


def check():
    with (Path(__file__).parent / "results/round614/open37.csv").open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f)}
    for k, t in SOURCES.items():
        assert blc.encode(t) == program(37, k) == rows[k]["program"]
        print(k, classify(t), prove(t))
        assert prove(t)
    for n in range(5, 20):
        q = n**n
        for a in (n, n*n, q, n*q, q*q):
            arithmetic(n, a)
    print("Far strip cells checked", sum(far(q) for q in (7, 9, 15, 27, 35)))
    print("Pair descent and gap checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
