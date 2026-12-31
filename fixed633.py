"""A forced power at a parity-dependent height and a nonerasing cycle. 633."""
from functools import cache

import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from symbolic import app, lam

K_CASE, R_CASE = 18673733, 18672415
H = {K_CASE: named(r"\x\a.a (a x a) (\z.x)"),
     R_CASE: named(r"\x\a.x (a x) (\z.z a)")}
SOURCE = {k: (named("D"), h) for k, h in H.items()}


def prove(t):
    for case, h in H.items():
        bases = (SOURCE[case], (h, h))
        # Additional pure probes preserve both obstructions.
        grade = "below-L" if case == K_CASE else "partial"
        if t in bases:
            return grade
        if lam(t):
            u = t[0]
            while app(u) and homogeneous(u[1]):
                u = u[0]
                if u in bases:
                    return grade


class Loop(Exception):
    pass


def products(case, residue, mod, limit=10):
    """Completed calls certify beta reductions. Active loops only for R."""
    assert mod in (2, 12) and 0 <= residue < mod and limit >= 2
    m = ("N", None, mod+residue)
    pending = {}
    stats = set()

    def h(x):
        return ("H", x, 1)

    def wrap(x):
        return ("K" if case == K_CASE else "R", x, 1)

    @cache
    def mul(x, y):
        key = x, y
        if key in pending:
            if case == R_CASE:
                raise Loop(len(pending)-pending[key])
            raise ValueError("unresolved erasing product")
        pending[key] = len(pending)
        try:
            a, u, p = x
            b, v, q = y
            if a == "N":
                if b == "N":
                    return "N", None, mod+pow(q, p, mod)
                if b == "K":
                    return y
                return b, v, mod+p*q % mod
            if p == 1:
                if a == "K":
                    return u
                if a == "R":
                    return mul(y, u)
                assert a == "H"
                if case == R_CASE:
                    return mul(mul(u, mul(y, u)), wrap(y))
                if b == "K":
                    return mul(v, wrap(u))
                return mul(mul(y, mul(mul(y, u), y)), wrap(u))
            trail = []
            while y not in trail:
                if len(trail) >= limit:
                    raise ValueError("no short return")
                trail.append(y)
                y = mul((a, u, 1), y)
            start = trail.index(y)
            period = len(trail)-start
            if mod % period:
                raise ValueError("missing divisor")
            stats.add((start, period))
            return trail[start+(p-start) % period]
        finally:
            del pending[key]

    return m, h, wrap, mul, stats


def find_level(parity, limit=10):
    """First i with X_i iterated on X_(i-1) settling at a numeral."""
    m, h, _, mul, stats = products(K_CASE, parity, 2, limit)
    levels = [m]
    for i in range(1, 8):
        levels.append(h(levels[-1]))
        x, y = levels[-1], levels[-2]
        seen = []
        while y not in seen and len(seen) < limit:
            seen.append(y)
            y = mul(x, y)
        if y == m and seen and seen[-1] == m:
            return i, [levels.index(a) for a in seen], stats
    raise ValueError("no fixed numeral")


def odd_cycle(residue):
    assert residue in (3, 9)
    m, h, _, mul, _ = products(R_CASE, residue, 12, 12)
    z = h(h(m))
    try:
        mul(z, z)
    except Loop as ex:
        return ex.args[0]
    raise ValueError("missing cycle")


def check():
    for k, t in SOURCE.items():
        assert blc.encode(t) == program(37, k)
        assert prove(t) == prove((H[k], H[k])) == prove(((t, (0, 0)),))
        print(k, blc.encode(t), prove(t))
    for parity, expected in enumerate(([3, 1, 0], [4, 2, 1, 0])):
        i, orbit, _ = find_level(parity)
        assert i == 4+parity and orbit == expected
        m, h, _, mul, stats = products(K_CASE, parity, 2)
        levels = [m]
        for _ in range(7):
            levels.append(h(levels[-1]))
        if parity:
            assert mul(levels[7], m) == levels[5]
            assert mul(levels[5], levels[3]) == levels[2]
        assert mul(levels[i], levels[i-1]) == levels[expected[1]]
        print("parity", parity, "forced level", i, "orbit", orbit,
              "route cycles", sorted(stats))
    assert [odd_cycle(r) for r in (3, 9)] == [4, 4]
    print("Odd multiples of 3, nonerasing cycles of length 4")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
