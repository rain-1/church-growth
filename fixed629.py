"""Fixed constructors, a forced loop and a residue certificate. Note 629."""
import csv
from functools import lru_cache
from pathlib import Path

import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from shortlist35 import nf
from symbolic import app, lam

H = {
    18670511: named(r"\a\b.a b (b (\z.z a))"),
    18673168: named(r"\a\b.b (\z.z a) (a b)"),
}
SOURCE = {k: (named("D"), h) for k, h in H.items()}
ALL = {*SOURCE.values(), *((h, h) for h in H.values())}


def prove(t):
    if t in ALL:
        return "below-L"
    if lam(t) and app(t[0]) and t[0][0] in ALL and homogeneous(t[0][1]):
        return "below-L"


class Loop(Exception):
    pass


def products(residue):
    """Products of numeral, R and H blocks, with long counts modulo 12."""
    assert residue in range(12)
    m = ("M", None, 12 + residue)
    stack = []

    def r(a):
        return ("R", a, 1)

    @lru_cache(None)
    def mul(x, y):
        if (x, y) in stack:
            raise Loop(len(stack) - stack.index((x, y)))
        stack.append((x, y))
        try:
            a, u, p = x
            b, v, q = y
            if a == "M":
                if b == "M":
                    return "M", None, 12 + pow(q, p, 12)
                return b, v, 12 + p*q % 12
            if p == 1:
                if a == "R":
                    return mul(y, u)
                assert a == "H"
                return mul(mul(y, r(u)), mul(u, y))
            seen = []
            while y not in seen:
                assert len(seen) < 12
                seen.append(y)
                y = mul((a, u, 1), y)
            j = seen.index(y)
            period = len(seen) - j
            assert 12 % period == 0
            return seen[j + (p-j) % period]
        finally:
            stack.pop()

    return m, r, mul


def odd_loop(residue):
    assert residue % 2
    m, r, mul = products(residue)
    y = m
    for _ in range(6):
        y = ("H", y, 1)
    try:
        mul(y, r(m))
    except Loop as loop:
        return loop.args[0]
    raise AssertionError("no loop")


def check():
    with (Path(__file__).parent / "results/round626/open37.csv").open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f)}
    for k, t in SOURCE.items():
        assert blc.encode(t) == rows[k]["program"] == program(37, k)
        assert prove(t) == prove((H[k], H[k])) == prove(((t, (0, 0)),)) == "below-L"
        assert not prove(((t, named("D")),))
        assert not prove((((t, 0), named("D")),))
        print(k, rows[k]["program"], "below-L")
    other = named(r"\a\b.a (b a) (\z.z b)")
    assert not prove((named("D"), other))
    for k, lhs, rhs in (
        (18670511, "h x c", r"x c (c (\z.z x))"),
        (18673168, "h x c", r"c (\z.z x) (x c)"),
    ):
        def compute(text):
            return nf((named(r"\h\x\c."+text), H[k]))
        assert compute(lhs) == compute(rhs)
    print("Odd loop lengths:", [odd_loop(r) for r in range(1, 12, 2)])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
