"""Families at 36 bits. See notes 602–605. No timeout confers a verdict."""
from functools import cache
import csv
from pathlib import Path

import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from symbolic import app, lam

BODIES = {
    7198000: r"D (\a.a m (\b.b a b))",
    7493734: r"m D (\a\b.b (\c.m) a)",
    8230710: r"m (\a\b.a a b b) (\a\b.m)",
    8556117: r"m (\a.a (\b\c.a c b)) (\a.m)",
    8557637: r"m (\a.a a (\b.b (a b))) (\a.m)",
    8557650: r"m (\a.a a (\b.b a b)) (\a.m)",
    8605027: r"m (\a.a (\b.b a b)) m (\a.m)",
    9361640: r"m (\a\b\c.m a c b) m",
    9394174: r"m (\a.a (\b\c.c (b c)) m) m",
    9493113: r"D (m (\a\b.a b a)) m",
    9680643: r"m (\a\b.b (\c.c a) b) m m",
    9680782: r"m (\a.a (\b\c.c (a c))) m m",
}
CASES = {named(r"\m."+body): k for k, body in BODIES.items()}
HISTORY = named(r"\a\b.a b a")
REV = named(r"\a\b.b (\c.c a) b")
FIX = named(r"\a.a (\b.b a b)")
PROJ = named(r"\a.a (\b\c.c (a c))")


def clock(t, step):
    while app(t) and homogeneous(t[0]):
        t = t[1]
        if t == step:
            return True
    return False


def rule(t):
    """Recognize independent pure clocks and seeds."""
    if not lam(t) or not app(t[0]):
        return
    a, b = t[0]
    if homogeneous(b) and app(a):
        if a[0] == named("D") and clock(a[1], HISTORY):
            return 605
        if homogeneous(a[1]) and clock(a[0], PROJ):
            return 602
        if homogeneous(a[1]) and clock(a[0], REV):
            return 604
    if b == (1,) and app(a) and homogeneous(a[1]) and clock(a[0], FIX):
        return 602


def prove(t):
    k = CASES.get(t)
    if k:
        return {7493734: 603, 9680643: 604, 9493113: 605}.get(k, 602)
    return rule(t)


def reverse_table(parity, top):
    """Note 604. Height 2i means X_i, 2i+1 means R X_i.

    Counts 1, 2, 3 mean one, even >=2, odd >=3.
    """
    if parity not in (0, 1) or top < 1:
        raise ValueError
    many = parity+2
    active = []

    def val(h):
        return h, 1 if h else many

    class Loop(Exception):
        pass

    @cache
    def mul(a, b):
        i, k = a
        if i == 0:
            return b[0], many
        if (a, b) in active:
            raise Loop(active[active.index((a, b)):] + [(a, b)])
        active.append((a, b))
        if k == 1:
            w = mul(b, val(i-1))
            if i % 2 == 0:
                w = mul(w, b)
        else:
            w = b
            for _ in range(k):
                w = mul((i, 1), w)
            # Cannot infer divergence from an optional lap.
            try:
                pair = mul((i, 1), mul((i, 1), w))
            except Loop as err:
                raise ValueError("unverified periodicity") from err
            if pair != w:
                raise ValueError("period does not divide two")
        active.pop()
        return w

    out = []
    for j in range(1, top+1):
        try:
            out.append((mul(val(2*j), val(2*j)), mul(val(2*j), val(0))))
        except Loop as e:
            return out, e.args[0]
    return out, None


def check():
    path = Path(__file__).parent / "results/round597/open.csv"
    with path.open() as f:
        rows = {int(r["rank"]): r["program"] for r in csv.DictReader(f)
                if r["bits"] == "36"}
    for t, k in CASES.items():
        assert blc.encode(t) == rows[k] == program(36, k)
        print(k, prove(t))
    for k in (8605027, 9493113, 9680643, 9680782):
        t = named(r"\m."+BODIES[k])
        assert rule(t) == prove(t)
    odd, loop = reverse_table(1, 25)
    assert not loop and all(d == (0, 3) and r == (2*i, 3)
                            for i, (d, r) in enumerate(odd))
    even, loop = reverse_table(0, 4)
    assert len(even) == 3 and loop and loop[0] == loop[-1]
    print("even return", loop)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
