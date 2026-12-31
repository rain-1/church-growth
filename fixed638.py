"""Reversal products and a moving boundary for 18675781, report 638."""
from functools import cache

import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from symbolic import app, lam

RANK = 18675781
K = named(r"\a\b.b (a (\z.z b)) a")
SOURCE = named(r"\m.m m"), K
BASES = SOURCE, (K, K)

# A marked height BIG+d encodes a variable multiple of six plus d.
# In the full program the variable is a multiple of twelve.
BIG = 1200
MIN = 240


def prove(t):
    if t in BASES:
        return "below-L"
    if lam(t):
        t = t[0]
        while app(t) and homogeneous(t[1]):
            t = t[0]
            if t in BASES:
                return "below-L"


class Loop(Exception):
    pass


def check_height(i):
    # No operation can silently turn a marked index into a small literal.
    assert 0 <= i < MIN or BIG-30 <= i <= BIG+12, i


def cycle(path, repeated, count):
    a = path.index(repeated)
    d = len(path)-a
    assert 12 % d == 0
    return path[a+(count-a) % d]


def engine(residue, lookup=None, cap=None):
    """Finite beta products. Count 1 = bare, 12..23 = long modulo 12."""
    assert residue in range(12)
    m = ("N", 0, residue+12)

    def tower(i):
        check_height(i)
        if cap is not None and i < BIG-30:
            assert i < 60  # Separate literals from any marked height at h >= 96.
        if i >= BIG-30:
            assert cap is not None and i <= cap
        return ("T", i, 1) if i else m

    def rev(x):
        if x == m:
            return tower(1)
        if x[0] == "T" and x[2] == 1:
            return tower(x[1]+1)
        return ("R", x, 1)

    active = set()

    @cache
    def mul(x, y):
        key = x, y
        if key in active:
            raise Loop
        active.add(key)
        try:
            a, u, p = x
            b, v, q = y
            if a == "N":
                if b == "N":
                    return "N", 0, 12+pow(q, p, 12)
                return b, v, 12+p*q % 12
            if p == 1:
                if a == "R":
                    return mul(y, u)
                if a == "T":
                    if b == "T" and q == 1:
                        return mul(m, tower(v-u if u <= v else u-v-1))
                    return mul(y, tower(u-1))
                assert a == "F"
                return mul(mul(y, mul(u, rev(y))), u)
            if a == b == "T":
                # P_1 T_j drains by at most j right operands M.
                if u == 1:
                    return mul(m, m)
                if q == 1 and max(u, v) >= BIG-30:
                    return lookup(u, p, v)
            trail = []
            while y not in trail:
                assert len(trail) < MIN
                trail.append(y)
                y = mul((a, u, 1), y)
            return cycle(trail, y, p)
        finally:
            active.remove(key)

    f = [tower(2)]
    for _ in range(7):
        f.append(("F", f[-1], 1))
    return m, f, tower, mul


def odd(residue):
    """Bases for the six-step recurrence and the diagonals j-2i."""
    assert residue % 2
    m, f, t, mul = engine(residue)
    for i in range(20, 26):
        assert mul(mul(m, t(2)), t(i)) == mul(m, t(1))
    assert mul(mul(m, t(1)), f[1]) == m
    barrier = (-9, 10, 5)[residue % 3]
    for c in range(barrier, 17, 3):
        try:
            z = mul(f[6], t(12+c))
        except Loop:
            assert c == barrier
            continue
        assert c != barrier
        expected = mul(m, f[5]) if c == 13 else mul(m, t(26)) if c == 16 else m
        assert z == expected, (residue, c, z)
    return barrier


def key(i, p, j):
    h = max(i, j)
    assert h >= BIG-30
    a = i-h if i >= BIG-30 else i
    b = j-h if j >= BIG-30 else j
    assert -10 <= a <= 10 and -10 <= b <= 10
    return a, p, b, h % 6


def instantiate(a, h):
    return h+a if a <= 0 else a


def verifier(residue, work):
    """Certify only the reversal products requested by the program."""
    m, _, t, literal = engine(residue)
    done, skips = set(), set()

    def predict(i, p, j):
        a, _, b, r = key(i, p, j)
        h = 48+r
        x, y = instantiate(a, h), instantiate(b, h)
        z = literal(("T", x, p), t(y))
        op, index, q = z
        if index <= 10:
            return z
        assert op == "T" and h-10 <= index < h
        return op, index+max(i, j)-h, q

    def request(i, p, j):
        work.add(key(i, p, j))
        return predict(i, p, j)

    def certify():
        while work:
            val = work.pop()
            if val in done:
                continue
            done.add(val)
            a, p, b, r = val
            h = BIG+r
            i, j = instantiate(a, h), instantiate(b, h)
            wanted = predict(i, p, j)
            # Finite bridge covering the endpoints of recursive descent.
            for height in range(36+r, 96, 6):
                x, y = instantiate(a, height), instantiate(b, height)
                op, k, q = wanted
                z = op, k-h+height if k >= BIG-30 else k, q
                assert z == literal(("T", x, p), t(y)), (val, height, z)

            def lower(u, q, v):
                assert h-18 <= max(u, v) < h
                return request(u, q, v)

            _, _, top, mul = engine(residue, lower, h)
            path = []
            z = top(j)
            while z not in path:
                assert len(path) < MIN
                # A repeating path at height six lower. Jump to the
                # concrete bridge, accounting for the remaining exponent.
                op, k, q = z
                if op == "T" and k >= BIG-30 and (op, k+6, q) in path:
                    span = len(path)-path.index((op, k+6, q))
                    assert span <= 6 and i <= 10 and len(path) <= 24
                    assert all(a == "T" and j >= BIG-30 for a, j, _ in path[-span:])
                    skips.add((val, span))
                    w = op, k-BIG+54, q
                    rest = []
                    while w not in rest:
                        assert len(rest) < 54+r-len(path)
                        rest.append(w)
                        w = literal(t(i), w)
                    assert span % (len(rest)-rest.index(w)) == 0
                    answer = cycle(rest, w, p-len(path))
                    break
                path.append(z)
                z = mul(top(i), z)
            else:
                answer = cycle(path, z, p)
            assert answer == wanted, (val, answer, wanted)
        return len(done), skips

    return request, certify


def even(residue):
    assert residue in range(0, 12, 2)
    n = BIG+residue
    request, certify = verifier(residue, set())
    m, f, t, mul = engine(residue, request, n)
    if residue % 3 == 0:
        # Split the P_2 T_(n-6) call manually. A repeated opaque tag
        # must not force another call to choose the same output.
        num = mul(m, m)
        p2 = mul(num, t(2))
        assert mul(f[4], t(n-4)) == mul(f[4], t(n-7)) == p2
        b3 = mul(num, f[3])
        assert mul(f[4], p2) == b3
        for arg in (m, b3):
            try:
                mul(f[4], arg)
            except Loop:
                continue
            raise ValueError("unclosed branch")
        level = 6
    else:
        for level in range(1, 8):
            try:
                mul(f[level], t(n-level))
            except Loop:
                break
        else:
            raise ValueError("unclosed diagonal")
    cells, skips = certify()
    return level, cells, skips


def check():
    assert blc.encode(SOURCE) == program(37, RANK) and prove(SOURCE) == "below-L"
    for r in range(12):
        if r % 2:
            print(RANK, "odd", r, "barrier", odd(r))
        else:
            level, cells, skips = even(r)
            print(RANK, "even", r, "level", level, "equations", cells,
                  "descent", sorted(skips))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
