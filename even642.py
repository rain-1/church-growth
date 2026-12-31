"""Application of long even reversal words. See report 642."""
from functools import cache

import blc
from fixed633 import H, R_CASE, SOURCE
from proof37 import homogeneous
from ranges import program
from symbolic import app, lam

BASES = SOURCE[R_CASE], (H[R_CASE], H[R_CASE])


def prove(t):
    if t in BASES:
        return "below-L"
    if lam(t) and app(t[0]) and t[0][0] in BASES and homogeneous(t[0][1]):
        return "below-L"


def products():
    """Finite exact height examples. A tuple lists counts from the bottom up.

    Large counts and numeral indices are capped only at the given bound.
    Every product either finishes before the cap or has its height checked
    using an orbit all of whose large representatives agree below the cap.
    """
    @cache
    def mul(x, y):
        if len(x) == 1:
            if len(y) == 1:
                return (min(cap, y[0]**x[0]),)
            return y[:-1]+(min(cap, x[0]*y[-1]),)
        if x[-1] == cap:
            path = []
            while y not in path:
                assert len(path) < cap
                path.append(y)
                y = mul(y, x[:-1])
            a = path.index(y)
            period = len(path)-a
            assert 2 % period == 0
            return path[a+(-a) % period]
        for _ in range(x[-1]):
            y = mul(y, x[:-1])
        return y

    cap = 80
    return cap, mul


def d(i):
    return 2*i-3


def countdown(n, z):
    """Check all heights that matter after the small square produced z."""
    assert n >= 8 and n % 2 == z % 2 == 0 and z >= n**n
    r = 2*n-3
    adjacent = z-3
    for i in range(3, r+1):
        assert adjacent >= 8*i+8
        square = adjacent-d(i-1)-1
        assert square == z-1-2*(i-2)*(i-1)
        if i < r:
            adjacent = square-d(i)-1
    # [Y_r]_n Y_(r-1), then Y_(r-1), then R [Y_r]_n
    h = adjacent-(n-1)*d(r)-d(r-1)
    assert h-2-n*d(r) >= max(8*r, (h-2+1)//2)
    h -= 1
    # T_1, Y_(r+1), T_2, Y_(r+2), T_3
    h -= 1
    for i in (r+1, r+2):
        assert h >= 8*i
        h -= d(i)+1
    assert h == z-(12*n*n-41*n+41) and h > 0
    return h


def check():
    assert blc.encode(BASES[0]) == program(37, R_CASE)
    assert all(prove(t) == "below-L" for t in BASES)
    for n in range(8, 102, 2):
        countdown(n, n**n)
    print(R_CASE, "even height z - (12 n² - 41 n + 41), tail below-L")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
