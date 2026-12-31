"""Infer and check an infinite product table for 37.13772261 (report 621)."""
from functools import cache
from typing import NamedTuple


class Block(NamedTuple):
    h: int
    z: bool = False
    p: int = 1
    var: str = ""

    def parent(self, k=0):
        # Only the finite sampler follows k all the way down. Symbolic
        # verification unfolds one constructor, always above CUT for tags.
        assert self.h > 0 and self.p == 1
        if self.h == 1 and self.z and k:
            return Block(k, False, 9, "k")
        if self.h == 2 and self.z and not k:
            return Block(1, False, 9)
        return self._replace(h=self.h-1, var=self.var if self.h > CUT else "")

    def power(self, p):
        assert p in (9, 3)
        if self == N:
            return N
        return self._replace(p=self.p*p % 12)


N = Block(0)
CUT = 10
TOP = 26


def table(residue, k=0):
    """Single calls on towers, including waiting powers as arguments."""
    assert residue in (3, 9)
    assert k in (0, 32)

    def unfold(x, y, app):
        # x = G a. On a numeral of index t this gives [a]_(t n^t).
        a = x.parent(k)
        if y == N:
            return a.power(9)
        return app(y, app(app(y, N), a))

    def apply(x, y, single):
        if x == N:
            return y.power(residue)
        if x.p == 1:
            return single(x, y)
        # A long exponent is at least 3. Prove a cycle valid for every
        # representative of its residue, from its least possible count.
        op = x._replace(p=1)
        for _ in range(x.p):
            y = single(op, y)
        saved = y
        for _ in range(12):
            y = single(op, y)
        assert y == saved, (op, x.p, saved, y)
        return saved

    @cache
    def learn(x, y):
        return unfold(x, y, small)

    def small(x, y):
        return apply(x, y, learn)

    def split(t):
        if t.h < CUT:
            assert not t.var, t
            return t, 0
        base = CUT + (t.h-CUT) % 3
        return Block(base, t.z, t.p), t.h-base

    @cache
    def guess(x, y):
        # Infer one affine answer from the representative and two shifts.
        a, i = split(x)
        b, j = split(y)
        r = learn(a, b)
        if a.h >= CUT and learn(a._replace(h=a.h+3), b).h != r.h:
            return r._replace(h=r.h+i, var=x.var)
        if b.h >= CUT and learn(a, b._replace(h=b.h+3)).h != r.h:
            return r._replace(h=r.h+j, var=y.var)
        return r

    def product(x, y):
        return apply(x, y, guess)

    def rows(tag):
        for h in range(1, TOP+3):
            for flag in range(1+int(h >= 2 or bool(k))):
                yield Block(h, bool(flag), 1, tag if h >= TOP else "")

    def check():
        count = 0
        for x in rows("i"):
            for y in rows("j"):
                for p in (1, 3, 9):
                    arg = y._replace(p=p)
                    a = guess(x, arg)
                    b = unfold(x, arg, product)
                    assert a == b, (x, arg, a, b)
                    count += 1
            assert guess(x, N) == unfold(x, N, product)
            count += 1
        return count
    return product, check


def cycle(residue):
    """Four U calls on any N. See report 621 for the two non-table steps."""
    app, verify = table(residue)
    cases = verify()
    y = Block(1)
    # p = t*n^t >= 81 and divisible by 3. Use h=30+3i to overapproximate p.
    assert app(y, Block(29, False, 1, "i")) == y.power(9)
    z = Block(31, True, 1, "i")  # Z_(p+1)
    u = app(y, z.parent())
    assert u == Block(27, True, 9, "i")
    v = app(u.power(9), z.parent())
    assert v == y.power(9)
    assert app(v, app(app(v, N), u)) == N
    high = z.parent().power(9)
    assert app(z, N) == high and app(z, high) == N
    assert app(Block(32, True, 1, "i"), high) == y.power(9)
    # r >= 3^81, r divisible by 3. Allow the cut k and r to vary independently.
    app, verify = table(residue, 32)
    cases += verify()
    assert app(y, Block(30, True, 1, "i")) == y.power(9)
    assert app(y, y.power(9)) == N
    assert app(y, N) == N
    return cases


def fifth_row(n):
    """Two concrete counterexamples to using only mod 12 on other inputs."""
    assert n in (5, 17)
    # Height zero includes only numerals with index congruent to n mod 60.
    # Keep one bare. For powers use the least representative >= 2.
    def long(p):
        return 2 + (p-2) % 60

    @cache
    def act(i, x):
        j, p = x
        if not i:
            return (j, long(p*n)) if j else (0, 1)
        if not j:
            return i-1, long(n*n) if i > 1 else 1
        a = repeat(j, p, (0, 1))
        b = repeat(*a, (i-1, 1))
        return repeat(j, p, b)

    def repeat(i, p, x):
        if p == 1:
            return act(i, x)
        assert 2 <= p <= 61
        for _ in range(p):
            x = act(i, x)
        saved = x
        for _ in range(60):
            x = act(i, x)
        assert x == saved
        return saved

    x = (0, 1)
    for h in (4, 3, 2, 1, 0):
        x = act(5, x)
        assert x[0] == h
    return repeat(5, long(n**(n+1)), (0, 1))[0]


def matches(t):
    """This family loses totality. No unrestricted record bound follows."""
    from odd37 import numeral, S
    from symbolic import app, lam
    if not lam(t):
        return False
    b = t[0]
    while app(b) and numeral(b[1]):
        b = b[0]
    if not app(b):
        return False
    count, f = b
    if not (lam(f) and lam(f[0])):
        return False
    body = f[0][0]
    if not (app(body) and body[0] == 0 and app(body[1])
            and body[1][1] == 1 and app(body[1][0]) and body[1][0][0] == 0
            and numeral(body[1][0][1], 2)):
        return False
    if not (app(count) and numeral(count[0])):
        return False
    while app(count) and numeral(count[0]):
        count = count[1]
    return count == S


def check():
    from blc import encode
    from blocks_bound import named
    from ranges import program
    t = named(r"\m.m D (\a\b.b (b m a))")
    assert encode(t) == program(37, 13772261) and matches(t)
    for r in (3, 9):
        print(f"13772261 residue {r} mod 12, {cycle(r)} symbolic identities checked")
    assert (fifth_row(5), fifth_row(17)) == (0, 1)
    print("Y5^w M at inputs 5 and 17: different heights despite identical residues mod 12")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
