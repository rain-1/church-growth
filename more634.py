"""Two more appends and a pure loop. See report 634."""
from functools import cache

import blc
from blocks_bound import named
from odd37 import numeral
from ranges import program
from symbolic import app, lam

RANK = 18890751
SOURCE = named(r"(\x.x (x x)) (\a\b.a b (\c.c a))")
OP = SOURCE[1]
J = (OP, OP)
SQUARE = (named("D"), OP)


PARTIAL = named(r"(\x.x x) (\a\b.b (a (\z.z b)) a)")
K = PARTIAL[1]


def finite():
    """Short products for the second family. Every long count is 0 mod 60."""
    def power(x):
        return x if x == "N" or x[0] == "p" else ("p", x)

    def r(x):
        return "r", x

    class Loop(Exception):
        pass

    def product(x, y):
        active = set()

        @cache
        def mul(a, b):
            key = a, b
            if key in active:
                raise Loop
            active.add(key)
            z = step(a, b)
            active.remove(key)
            return z

        def step(a, b):
            if a == "N":
                return power(b)
            kind, v = a
            if kind == "r":
                return mul(b, v)
            if kind == "f":
                return mul(mul(b, mul(v, r(b))), v)
            assert kind == "p"
            seen = {}
            for k in range(61):
                if b in seen:
                    lo = seen[b]
                    assert 60 % (k-lo) == 0
                    return list(seen)[lo+(60-lo) % (k-lo)]
                seen[b] = k
                if k < 60:
                    b = mul(v, b)
            raise ValueError("unverified power")

        try:
            return mul(x, y)
        except Loop:
            return None

    n = "N"
    p1, p2 = power(r(n)), power(r(r(n)))
    f = [r(r(n))]
    for _ in range(4):
        f.append(("f", f[-1]))
    assert product(f[2], p1) == power(f[1])
    assert product(f[2], power(f[1])) == p1
    assert product(power(f[1]), f[3]) == p2
    assert product(f[4], p2) == power(f[3])
    assert product(f[4], n) is None
    assert product(f[4], power(f[3])) is None


def spine(t):
    """Recognize H^[k](H H), allowing k = 0 and the two source spellings."""
    while app(t) and t[0] == OP and t != J:
        t = t[1]
    return t in (J, SOURCE, SQUARE)


def prove(t):
    if t in (PARTIAL, (K, K)):
        return "partial"
    if spine(t):
        return "below-L"
    if lam(t):
        u = t[0]
        while app(u) and numeral(u[1]):
            u = u[0]
            if u in (PARTIAL, (K, K)):
                return "partial"
            if spine(u):
                return "below-L"


def advance(a, b):
    """One return of (H (R^a H)) (R^b H) to that shape."""
    if a == 0:
        return b, 1
    # (R^a H) (R^b H) (R^(a+1) H). Keep flipping the inner pair.
    u, v = a, b
    while u:
        u, v = v, u-1
    return v, a+1


def trap():
    path = []
    x = (0, 0)
    while x not in path:
        assert len(path) < 20
        path.append(x)
        x = advance(*x)
    i = path.index(x)
    return path[:i], path[i:]


def verify(n, cut=16, base=24):
    """Verify all products and the one- or two-append law for one residue."""
    assert base > cut > 1
    m = 60 if n % 2 == 0 else 4
    n %= m
    step = 3 if n % 2 == 0 else 2
    # (kind, height, count, variable). Large counts use m + residue.
    N = ('N', 0, n+m, '')
    H = ('H', 0, 1, '')

    def child(t, x, d=0):
        return t, x[1]+d, 1, x[3]

    periods = set()

    @cache
    def bare(x, y):
        return unfold(x, y, sample)

    def products(single):
        @cache
        def mul(x, y):
            a, i, p, tag = x
            b, j, q, v = y
            assert a in ('N', 'Y', 'V') and (a != 'N' or y != H)
            if a == 'N':
                return b, j, m+(pow(q, p, m) if b == 'N' else p*q%m), v
            if p == 1:
                return single(x, y)
            seen = {}
            x = child(a, x)
            for k in range(41):
                if y in seen:
                    lo = seen[y]
                    d = k-lo
                    assert m%d == 0, (x, y, d)
                    periods.add(d)
                    return list(seen)[lo+(p-lo)%d]
                seen[y] = k
                y = single(x, y)
            raise ValueError((x, y))
        return mul

    def unfold(x, y, mul):
        a, i, p, tag = x
        assert a in ('Y', 'V') and p == 1
        if a == 'V':
            if y == H:
                return child('Y', x, 1)
            return mul(y, child('Y', x))
        if i == 0:
            assert y != H
            return mul(y, N)
        if i == 1 and y == H:
            return mul(mul(N, child('V', x, -1)), child('Y', x, -1))
        return mul(mul(child('Y', x, -1), y), child('V', x, -1))

    # Finite samples only propose affine answers.
    sample = products(bare)

    def split(t):
        a, i, p, v = t
        if i < cut:
            assert not v, t
            return t, None
        h = cut+(i-cut)%step
        return (a, h, p, ''), i-h

    def add(t, d, v=''):
        return t[0], t[1]+d, t[2], v

    @cache
    def candidate(x, y):
        a, i = split(x)
        b, j = split(y)
        r = bare(a, b)
        if i is not None and bare(add(a, step), b) != r:
            return add(r, i, x[3])
        if j is not None and bare(a, add(b, step)) != r:
            return add(r, j, y[3])
        return r

    mul = products(candidate)
    counts = {pow(n, t, m)+m for t in range(1, 9)}
    assert all(m+(p*q)%m in counts and m+pow(p, q, m) in counts
               for p in counts for q in counts)

    def blocks(tag, cs):
        return [(a, i, p, tag if i >= base else '') for a in ('Y', 'V')
                for i in range(base+step) for p in cs]

    rows = blocks('i', [1])
    columns = blocks('j', [1, *counts])+[('N', 0, p, '') for p in counts]+[H]
    # Every bare-left equation at all heights, with independent i, j.
    equations = 0
    for x in rows:
        for y in columns:
            if x[:2] == ('Y', 0) and y == H:
                continue
            u = candidate(x, y)
            v = unfold(x, y, mul)
            assert u == v, (x, y, u, v)
            assert u[0] in ('N', 'Y', 'V') and u[2] in counts | {1}
            if u[0] == 'N':
                assert u[1] == 0 and not u[3] and u[2] in counts
            split(u)
            equations += 1
    # Use one common height variable for the probe, at every high residue.
    out = []
    for i in range(base, base+step):
        x = ('Y', i, 1, 'i')
        for k in range(1, 10):
            x = mul(x, H)
            if x[0] == 'N':
                break
        else:
            raise ValueError(x)
        out.append(k)
    return out, equations, periods


def check():
    assert blc.encode(PARTIAL) == program(37, 18675781) and prove(PARTIAL) == "partial"
    finite()
    print(18675781, "six finite products checked for multiples of 60")
    assert blc.encode(SOURCE) == program(37, RANK) and prove(SOURCE) == "below-L"
    prefix, cycle = trap()
    assert cycle == [(0, 4), (4, 1), (2, 5), (3, 3)]
    total, periods = 0, set()
    for n in [1, 3] + list(range(0, 60, 2)):
        hits, count, used = verify(n)
        assert hits == ([2, 1] if n % 2 else [2, 1, 2])
        total += count
        periods.update(used)
    print(RANK, blc.encode(SOURCE), prove(SOURCE))
    print("Ordinary product equations", total, "orbit periods", sorted(periods))
    print("Right H copies to first numeral, odd [2, 1], even [2, 1, 2]")
    print("Pure loop", prefix, cycle)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
