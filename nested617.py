"""Nested update recognizers and finite checks in report 617."""
import csv
from pathlib import Path

import blc
from blocks_bound import named
from negative42 import observe
from proof37 import homogeneous
from ranges import program
from symbolic import app, lam

BODIES = {
    17237344: r"\b\c\d.a d b",
    17237767: r"\b\c.b c (c a)",
    17237790: r"\b\c.c a (c b)",
    17237985: r"\b\c.c (\d.m) b",
    17238109: r"\b\c.c b a c",
}


def source(k):
    return named(r"\m.m (\a.a ("+BODIES[k]+")) m")


STEPS = {source(k)[0][0][1]: k for k in BODIES}
DIVERGE = {17237790, 17238109}


def subtree(t, q):
    return t == q or app(t) and (subtree(t[0], q) or subtree(t[1], q))


def method(t):
    if not lam(t):
        return
    body = t[0]
    while app(body) and homogeneous(body[1]):
        head, seed = body
        if app(head) and homogeneous(head[0]):
            step = head[1]
            while app(step) and homogeneous(step[0]):
                step = step[1]
            k = STEPS.get(step)
            if k in DIVERGE:
                return k
            if k == 17237344 and (step != head[1] or not subtree(seed, head[0])):
                return
            if body == t[0] and k and (k != 17237985 or seed == 0):
                return k
        body = head


def prove(t):
    if method(t):
        return "below-L"


def reset(s):
    """17237767 from C_s, for s >= 5."""
    if s < 5:
        raise ValueError(s)
    if s % 3 == 1:
        return 3
    return 5 if s % 6 == 5 else 4


def forced(s):
    """17237985, regenerate by stripping the two tower heights."""
    if s < 5 or s % 2 == 0:
        raise ValueError(s)
    i, j = s, 2*s-1
    while i > 2 and j > 2:
        i, j = j-1, i-1
    assert (i, j) == (s+1, 2)
    return s-3


def check():
    path = Path(__file__).parent / "results/round614/open37.csv"
    with path.open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f)}
    for k in BODIES:
        t = source(k)
        assert blc.encode(t) == rows[k]["program"] == program(37, k)
        assert method(t) == k and prove(t) == "below-L"
        assert observe(t, 0) == 0 and observe(t, 1) == "shape"
        print(k, blc.encode(t))
    for n in range(5, 200, 2):
        assert forced(n) >= 2
    for n in range(2, 10):
        assert observe(source(17237344), n, 30000) == "shape"
        expected = "head-loop" if n >= 5 and n % 2 else n if n % 4 == 0 else "shape"
        assert observe(source(17237985), n, 30000) == expected
    print("Tower checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
