"""Nonerasing probe and period discovery for 37-bit contenders, report 630."""
import csv
from collections import Counter
from math import lcm
from pathlib import Path

import blc
from blocks_bound import named
from odd37 import numeral
from ranges import program
from symbolic import app, lam

SOURCE = {
    17785342: named(r"\m.m (\a.a (\b\c.a (c b))) m m"),
    18677956: named(r"(\x.x x) (\a\b.a b (\c.c a) b)"),
}
H = SOURCE[18677956][1]
FIXED = (SOURCE[18677956], (H, H))


def update(x):
    """a^k (lambda b c. W(c b)), k>0, W a word of a and numerals."""
    if not (lam(x) and app(x[0]) and x[0][0] == 0):
        return False
    t = x[0]
    while app(t) and t[0] == 0:
        t = t[1]
    if not (lam(t) and lam(t[0])):
        return False
    t = t[0][0]
    used = False
    while app(t) and (t[0] == 2 or numeral(t[0], 3)):
        used |= t[0] == 2
        t = t[1]
    return used and t == (0, 1)


def family(t):
    if t in FIXED:
        return "period"
    if not lam(t):
        return
    b = t[0]
    while app(b) and numeral(b[1]):
        if b[0] in FIXED:
            return "period"
        b = b[0]
    if not (app(t[0]) and numeral(t[0][1])):
        return
    f = t[0][0]
    if not (app(f) and numeral(f[1]) and app(f[0]) and numeral(f[0][0])):
        return
    f = f[0]
    while app(f) and numeral(f[0]):
        f = f[1]
    if update(f):
        return "probe"


def prove(t):
    if family(t):
        return "below-L"


class Refine(Exception):
    """A count's residue class does not yet select a unique phase."""


class Loop(Exception):
    """Repeated demanded product, modulo tags."""


class Unknown(Exception):
    """No conclusion within these proof rules."""


def certify(r, mod, limit=10):
    """Prove nonnormalization of H H C_n for n >= limit of residue r.

    Count 1 is bare, mod..2*mod-1 are large counts. A high tower's
    argument is retained, but its height is needed only for a prefix.
    """
    assert mod in (4, 20, 60) and 0 <= r < mod and limit >= 5
    h, m = ("H", 1), ("N", mod+r)
    active, done, periods = {}, {}, set()
    peak = 0

    def rev(x):
        return ("R", x, 1)

    def lift(x):
        return ("Y", x, 1)

    def product(x, y):
        key = x, y
        if key in done:
            return done[key]
        if key in active:
            raise Loop(len(active)-active[key])
        active[key] = len(active)
        z = step(x, y)
        del active[key]
        done[key] = z
        return z

    def step(x, y):
        nonlocal peak
        op, p, q = x[0], x[-1], y[-1]
        if op == "N":
            if y[0] == "N":
                return "N", mod+pow(q, p, mod)
            return y[:-1]+(mod+p*q % mod,)
        if p > 1:
            if op == "H":
                return "tower", y, 1
            base = x[:-1]+(1,)
            trail, seen = [], {}
            for i in range(limit+1):
                peak = max(peak, i)
                if y in seen:
                    a = seen[y]
                    period = i-a
                    if mod % period:
                        raise Refine(period)
                    periods.add(period)
                    return trail[a+(p-a) % period]
                if i == limit:
                    raise Unknown("no certified period")
                seen[y] = i
                trail.append(y)
                y = product(base, y)
        if op == "H":
            return lift(y)
        if op == "Y":
            a = x[1]
            return product(product(product(a, y), rev(a)), y)
        if op == "R":
            return product(y, x[1])
        if op == "tower":
            # A failure inside this prefix refutes the original call.
            # A successful prefix gives no estimate of the full value.
            z = x[1]
            for _ in range(5):
                z = lift(z)
            product(z, y)
            raise Unknown("tower prefix returned")
        raise Unknown(op)

    try:
        product(lift(h), m)
    except Loop as loop:
        return loop.args[0], tuple(sorted(periods)), peak
    raise Unknown("prefix returned")


def discover():
    """Split only the classes which need a larger modulus."""
    work = [(r, 4) for r in range(4)]
    proved, splits = {}, {}
    while work:
        r, mod = work.pop()
        try:
            proved[r, mod] = certify(r, mod)
        except Refine as e:
            d = e.args[0]
            nxt = lcm(mod, d)
            if nxt not in (4, 20, 60):
                raise Unknown("unsupported exponent modulus")
            splits[r, mod] = d
            work.extend((j, nxt) for j in range(r, nxt, mod))
    return splits, proved


def check():
    with (Path(__file__).parent / "results/round626/open37.csv").open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f)}
    for k, t in SOURCE.items():
        assert blc.encode(t) == program(37, k) == rows[k]["program"]
        assert prove(t) == "below-L"
        print(k, family(t))
    splits, proved = discover()
    print("required periods", sorted(splits.items()))
    print("leaf moduli", Counter(d for r, d in proved))
    print("loop lengths", Counter(p[0] for p in proved.values()))
    print("latest completed orbit", max(p[2] for p in proved.values()))
    assert all(sum(n % d == r for r, d in proved) == 1 for n in range(60))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
