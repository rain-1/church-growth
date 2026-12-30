"""Sufficient conditions for small tail records. Reports 610 and 611."""
import csv
from pathlib import Path

import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from symbolic import app, lam

BODIES = {
    17237239: r"\b\c\d.b (a d)",
    17237261: r"\b\c\d.a (b d)",
    17237316: r"\b\c\d.c c a",
    17237820: r"\b\c.c m (\d.b)",
    17237826: r"\b\c.b a (\d.b)",
    17237828: r"\b\c.b a (c c)",
    17238080: r"\b\c.b (c a) c",
    17238128: r"\b\c.b a c c",
    17238552: r"\b.a (b a (\c.b))",
    17238991: r"\b.b a (a (\c.b))",
    17239053: r"\b.b m (\c.c b)",
}


def source(k):
    return named(r"\m.m (\a.a ("+BODIES[k]+")) m")


STEPS = {source(k)[0][0][1]: k for k in BODIES}
EXACT = {source(k): k for k in (17237820, 17239053)}


def copies(step):
    """Sum leaves across the spine after b X. Only c-trees are admissible."""
    if not lam(step) or not app(step[0]) or step[0][0] != 0:
        return 0
    body = step[0][1]
    if not lam(body) or not lam(body[0]):
        return 0
    t = body[0][0]
    count = 0
    while app(t) and (leaves := homogeneous(t[1])):
        count += leaves
        t = t[0]
    return count if t == (1, 2) else 0


def subtree(t, q):
    return t == q or app(t) and (subtree(t[0], q) or subtree(t[1], q))


def recognize(t):
    if t in EXACT:
        return 611, str(EXACT[t])
    if not lam(t):
        return
    body = t[0]
    while app(body) and homogeneous(body[1]):
        head, seed = body
        step = head
        count = 0
        while app(step) and homogeneous(step[0]):
            step = step[1]
            count += 1
        if count:
            if (n := copies(step)) >= 2:
                return 610, f"{n}-leaves"
            k = STEPS.get(step)
            if k == 17238080:
                return 610, "inside"
            if body == t[0]:
                if k in (17237239, 17237261) and count == 1 and subtree(seed, head[0]):
                    return 611, f"padding-{k}"
                if k in (17237316, 17237826, 17238552, 17238991):
                    return 611, f"reset-{k}"
        body = head


def prove(t):
    if recognize(t):
        return "below-L"


def period(k, s):
    """Returns 'loop' or the number of moves to the next numeral, s>=8."""
    if s < 8:
        raise ValueError(s)
    if k == 17237316:
        return 7
    if k == 17237826:
        return 3 if s % 3 == 1 else 5
    if k in (17238552, 17238991):
        return (4, "loop", 3)[s % 3]
    raise ValueError(k)


def delay(k, s):
    """Count of exponentiations in one completed numerical round, s>=8."""
    if period(k, s) == "loop":
        raise ValueError("no numerical return")
    if k == 17237316:
        q = s**s
        return q*q+q-3
    if k == 17238552:
        return (s*s+s)//3+1+(s-1)//3
    return 0


def check():
    path = Path(__file__).parent / "results/round606/open37.csv"
    with path.open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f)}
    for k in BODIES:
        t = source(k)
        assert blc.encode(t) == rows[k]["program"] == program(37, k)
        assert recognize(t)
        print(k, *recognize(t))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
