"""Decorated D towers, a second height coordinate and a moving H index.

See report 643. This module checks the schematic equations. The well-founded
induction, numerical guards and terminal self-call are explained in the report.
"""

import gap639
from functools import cache

RAD = 10000
TAG = tuple(RAD**i for i in range(1, 7))


def literal(h):
    """Read the constant of a short affine expression with variables 4k."""
    s = h % RAD
    return s - RAD if s > RAD // 2 else s


def coeffs(h):
    n = literal(h)
    assert abs(n) < 500, (h, n)
    for t in TAG:
        u = literal(h // t if n >= 0 else (h + 500) // t)
        if u:
            yield t, u


class NeedSplit(Exception):
    pass


def valid(h, gap=False):
    n = literal(h)
    assert 0 <= h < RAD**7
    if n == h:
        assert n >= 0
        return n
    assert n + sum(t * u for t, u in coeffs(h)) == h, (h, n, list(coeffs(h)))
    if n < 1 or (gap and n < cut) or any(u < 0 for _, u in coeffs(h)):
        raise NeedSplit(h)
    assert all(u == 1 for _, u in coeffs(h))
    return n


def T(h):
    return (h,) if h else ()


def power(x):
    return (-abs(x[0]),) + x[1:] if x else ()


def base(x):
    return (abs(x[0]),) + x[1:] if x else ()


def parent(x):
    """Remove one outer D, promoting an internal power flag if necessary."""
    a = x[0] - (x[1] if len(x) > 1 else 0)
    assert a == 1 or valid(a) >= 2
    h = x[0] - 1
    if not h:
        return ()
    if len(x) > 1 and h == x[1]:
        return power(x[1:])
    return (h,) + x[1:]


def expand(x, y, call):
    z = parent(x)
    if not y:
        return power(z)
    a = base(y)
    if y[0] > 0:
        return call(a, call(a, z))
    seen = {}
    for m in range(81):
        if z in seen:
            k = seen[z]
            assert m - k in (1, 2)
            return list(seen)[k + (-k) % (m - k)]
        seen[z] = m
        if m < 80:
            z = call(a, z)
    raise ValueError(("too long", x, y, list(seen)[:8]))


@cache
def finite(x, y):
    if y == (-2,):
        assert x[0] < 80
        return power(T(1 - x[0] % 2))
    return expand(x, y, finite)


def shift(x, delta):
    return tuple((h + delta[abs(h)]) if h > 0 else (h - delta[-h]) for h in x)


def heights(x, y):
    return sorted(set(map(abs, x + y)))


cut = 16


def closure():
    """Return a product proposer and its deferred proof obligations."""
    todo = set()
    done = set()
    nr = 0
    ns = 0

    def use(x, y):
        """Normalize the gaps between consecutive heights on both sides."""
        if not y:
            return power(parent(x))
        hs = heights(x, y)
        prev = 0
        off = {}
        accum = 0
        for h in hs:
            g = h - prev
            n = valid(g, True)
            if n >= cut:
                accum += g - cut - (n - cut) % 4
            off[h] = -accum
            prev = h
        if y == (-2,):
            return power(T(1 - x[0] % 2))
        if len(x) == 2 and x[1] % 4 == 2 and len(y) == 1 and y[0] < 0 and y[0] % 4 == 2:
            return () if x[0] % 2 else (y[0] + 1,)
        a, b = shift(x, off), shift(y, off)
        if (a, b) not in done:
            todo.add((a, b))
        out = finite(a, b)
        if not out:
            return ()
        inv = {h + off[h]: -off[h] for h in hs}

        def translate(t):
            return inv[min(h for h in inv if h >= t)]

        return shift(out, {abs(t): translate(abs(t)) for t in out})

    # Secondary table with independent m and r, l=2 or l>=6 fixed mod4
    rel = set()
    covered = set()

    def aux(x, y, l):
        """Use r and m instead of r and l+m for the special countdown."""
        if not y:
            return power(parent(x))

        def isS(x):
            return len(x) == 2 and x[1] == l

        if len(x) == 1 and y == (-l,):
            return () if x[0] % 2 else (1 - l,)
        if isS(x) == isS(y):
            return use(x, y)
        rev = isS(x)
        s, t = (x, y) if rev else (y, x)
        m, r = abs(s[0]) - l, abs(t[0])
        if rev and y[0] < 0 and r % 4 == 2:
            return () if m % 2 else (1 - r,)
        if rev and m == 1:
            if y[0] == 2:
                return () if l == 2 else (2 - l,)
            return power(T(r - 1)) if r % 2 else ()
        g1 = min(m, r)
        g2 = abs(m - r)

        def delta(g):
            n = valid(g, True)
            return g - cut - (n - cut) % 4 if n >= cut else 0

        a, b = delta(g1), delta(g2)
        u = m - a - (b if m > r else 0)
        v = r - a - (b if r > m else 0)
        key = l == 2, u, v, rev, y[0] < 0
        if key not in covered:
            rel.add(key)

        def sample(ll):
            aa, bb = relpair(ll, *key[1:])
            return finite(aa, bb)

        if l == 2:
            z = sample(2)
        else:
            z = sample(6)
        if not z:
            return ()
        if len(z) == 2:
            return z[0] - (l - (2 if l == 2 else 6)) - (m - u), l
        if l != 2 and sample(10) == (z[0] - 4,):
            return (z[0] - (l - 6),)
        if z[0] == -(2 if l == 2 else 6) and (l == 2 or sample(10) == (-10,)):
            return (-l,)
        return (z[0] - (r - v),)

    def relpair(l, u, v, rev, p):
        i, j = (u + l, l), (v,)
        if not rev:
            i, j = j, i
        return i, power(j) if p else j

    def relcheck(q, u, v, rev, p):
        """Check a relative cell and the predicted threshold against r."""
        l = 2 if q else TAG[2] + 6
        if min(u, v) >= cut:
            u += TAG[0]
            v += TAG[0]
        if abs(u - v) >= cut:
            if u > v:
                u += TAG[1]
            else:
                v += TAG[1]

        def prove2(l, u, v):
            x, y = relpair(l, u, v, rev, p)
            try:
                guess = aux(x, y, l)
                real = expand(x, y, lambda a, b: aux(a, b, l))
                if not rev and v % 4 == 2 and v != 2:
                    short = u % 2 and u < v - (1 if l == 2 else 3)
                    assert guess == (() if short else power(parent((u + l, l)))), (
                        u,
                        l,
                        v,
                        guess,
                    )
                assert guess == real, (x, y, guess, real, l, u, v)
            except NeedSplit as exc:
                t = next(t for t, c in coeffs(exc.args[0]) if c > 0)
                for z in (-t, 4):
                    prove2(*(h + z * (h // t % RAD) for h in (l, u, v)))

        prove2(l, u, v)

    for l in (2, 6):
        for r in range(6, 2 * cut + 10, 4):
            for m in range(1, r + cut + 4):
                if min(r, m) >= cut + 4 or abs(m - r) >= cut + 4:
                    continue
                for p in (False, True):
                    rel.add((l == 2, m, r, False, p))

    def prove(x, y):
        """Split off a literal first value only where an overlap requires it."""
        nonlocal nr, ns
        try:
            actual = expand(x, y, use)
            expected = use(x, y)
            assert actual == expected, (x, y, actual, expected)
            nr += 1
        except NeedSplit as exc:
            ns += 1
            g = exc.args[0]
            t = next(t for t, u in coeffs(g) if u > 0)
            for s in (-t, 4):
                delta = {h: s * (h // t % RAD) for h in heights(x, y)}
                prove(shift(x, delta), shift(y, delta))

    def close():
        while rel:
            k = rel.pop()
            covered.add(k)
            relcheck(*k)

        while todo:
            x, y = todo.pop()
            done.add((x, y))
            prev = 0
            extra = 0
            off = {}
            it = iter(TAG)
            for h in heights(x, y):
                if h - prev >= cut:
                    extra += next(it)
                off[h] = extra
                prev = h
            prove(shift(x, off), shift(y, off))
        return len(covered), len(done), nr, ns

    return use, close


def ctor(kind, x):
    if isreg(x):
        if kind == "p":
            return power(x)
        if kind == "d":
            if not x:
                return (1,)
            if x[0] < 0:
                return (1 - x[0], -x[0]) + x[1:]
            return (x[0] + 1,) + x[1:]
    if kind == "p" and x[0] == "p":
        return x
    return (kind, x)


def isreg(x):
    return not x or isinstance(x[0], int)


def powerX(x):
    return ctor("p", x)


def D(x):
    return ctor("d", x)


def H(x):
    return ctor("h", x)


Z = ("ih",)


def evaluate(use, ell=None, j=None):
    """When ell is set, Z is an abstract B with the preceding invariant."""

    @cache
    def app(x, y):
        if x == Z:
            assert y
            return predict(ell, y)
        if not x:
            return powerX(y)
        if isreg(x):
            if x[0] < 0:
                return repeat(base(x), y)
            if isreg(y):
                if y and (len(x) > 1 or len(y) > 1 or y == (-2,)):
                    for a in (x, y):
                        b = abs(a[-1])
                        if (len(a) > 1 or a[0] < 0) and b % 4 == 2:
                            for size in (x[0], abs(y[0])):
                                if size - b > 39:
                                    assert len(a) > 1 and j is not None
                                    assert valid(j + 10 - size) >= 1
                return use(x, y)
            return app(y, app(y, parent(x)))
        k, v = x
        if k == "p":
            return repeat(v, y)
        if k == "d":
            return app(y, app(y, v))
        if k == "h":
            if v != Z:
                if not y:
                    assert v == D((-j,))
                    return powerX(v)
                if isreg(y) and len(y) == 1 and y[0] < 0 and y[0] % 4 == 2:
                    assert valid(-y[0] + 31 - j) >= 1
            return app(app(v, D(y)), v)
        raise ValueError(x)

    def repeat(x, y):
        seen = {}
        for i in range(41):
            if y in seen:
                s = seen[y]
                d = i - s
                assert d in (1, 2)
                return list(seen)[s + (-s) % d]
            seen[y] = i
            if i < 40:
                y = app(x, y)
        raise ValueError(("repeat", x, y))

    return app


def predict(l, y):
    """One of two answers, at heights l and l-2."""
    if not y:
        assert l == 3
        return (-l,)
    assert isreg(y)
    if len(y) == 1 and y[0] > 0:
        k = y[0] - l
        assert k in (-1, -2, -3) or (k % 4 == 1 and valid(k) >= 41), (l, y)
        return (2 - l,) if k == -1 else (-l,)
    h = abs(y[-1])
    v = abs(y[0])
    assert y[0] < 0 and len(y) == 1 or y[0] > 0 and len(y) == 2, (l, y)
    assert v in (l, l - 2), (l, y)
    down = (h not in (2, 6)) if v == l else (h != 2 and h % 4 == 2)
    return (2 - l,) if down else (-l,)


def cases(start=0):
    """Literal initial rows, then four independent arithmetic progressions."""
    yield from range(start, 40)
    yield from range(40 + TAG[0], 44 + TAG[0])


def suite(use):
    """Induction on i using l=j+4-i, then the descending external powers."""

    @cache
    def init(j):
        return evaluate(use, j=j)

    def B(i, j):
        x = D((-j,))
        for _ in range(i):
            x = H(x)
        return x

    def asks(l, y):
        target = predict(l, y)
        if l % 4 == 1 and literal(l) >= 37:
            got = init(l)(B(4, l), y)
            assert target == got, ("base", l, y, target, got)
        got = evaluate(use, l + 1)(H(Z), y)
        assert target == got, ("step", l, y, target, got)

    for l in cases(3):
        for d in (-1, -2, -3, TAG[1] + 41):
            asks(l, T(l + d))
    for h in cases(1):
        for m in cases():
            if m >= TAG[0]:
                m += TAG[1] - TAG[0]
            for a in (0, 2):
                l = h + m + a
                if literal(l) >= 3:
                    asks(l, (h + m, h) if m else (-h,))
    for j in (TAG[0] + 41,):
        for i in range(4):
            k = j + TAG[1] + 46 - i
            z = init(j)((-k,), B(i, j))
            assert z == (1 - k,), (j, i, z)
    for l in cases(5):
        k = l + TAG[1] + 42
        z = evaluate(use, l)((-k,), Z)
        assert z == (() if l == 5 else (1 - k,)), (l, z)
    # Ordinary laws used by the relative-height proof
    for a in cases(1):
        for d in cases():
            if d >= TAG[0]:
                d += TAG[1] - TAG[0]
            for t, l in ((a, a + d), (a + d, a)):
                if l % 4 != 2:
                    continue
                assert use(T(t), (-l,)) == (() if t % 2 else (1 - l,))
                if t % 2 == 0 and t != 2:
                    assert use(T(t), (1 - l,)) == ()


def prove(t):
    if gap639.prove(t):
        return "below-L"


def check():
    if not __debug__:
        raise RuntimeError("run with assertions")
    gap639.check()
    use, close = closure()
    suite(use)
    sizes = close()
    print("relative rules, absolute rules, checked absolute cells, splits:", sizes)
    return sizes


if __name__ == "__main__":
    check()
