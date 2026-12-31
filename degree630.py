"""Finite grades exclude literal scores. See report 630c."""
import csv
from itertools import product
from pathlib import Path

import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from symbolic import app, lam

RANK = 17238117
SOURCE = named(r"\m.m (\a.a (\b\c.c a b c)) m")


def mul(x, y):
    return max(x - 1, y)


def value(t, c, b, x):
    if t in (0, 1, 2):
        return (c, b, x)[t]
    if app(t):
        return mul(value(t[0], c, b, x), value(t[1], c, b, x))
    raise ValueError


def constructor(t):
    if not (lam(t) and lam(t[0])):
        return False
    body = head = t[0][0]
    while app(head):
        head = head[0]
    if head != 0:
        return False
    try:
        # The equality forces b and c to occur. Check x separately.
        return (uses_x(body)
                and all(value(body, c, b, x) == mul(mul(2, b), c)
                        for c, b, x in product(range(3), repeat=3)))
    except ValueError:
        return False


def uses_x(t):
    if app(t):
        return uses_x(t[0]) or uses_x(t[1])
    return t == 2


def method(t):
    if not (lam(t) and app(t[0]) and homogeneous(t[0][1])):
        return
    step = t[0][0]
    if not (app(step) and homogeneous(step[0])):
        return
    while app(step) and homogeneous(step[0]):
        step = step[1]
    if (lam(step) and app(step[0]) and step[0][0] == 0
            and constructor(step[0][1])):
        return RANK


def prove(t):
    if method(t):
        return "below-L"


def check():
    with (Path(__file__).parent / "results/round626/open37.csv").open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f)}
    assert blc.encode(SOURCE) == rows[RANK]["program"] == program(37, RANK)
    assert prove(SOURCE) == "below-L"
    assert prove(named(r"\m.m ((m m) (\a.a (\b\c.c a a b c))) (m m)"))
    for body in ("c (c b) a", "c b (c a)", "c (c a) b", "c b c",
                 "c a b m", r"c a b (\z.z)", "b a b c"):
        assert not prove(named(r"\m.m (\a.a (\b\c." + body + ")) m"))
    for x, y in product(range(3), repeat=2):
        assert mul(0, y) == y
        assert mul(x, mul(x, y)) == mul(x, y)
        assert mul(x, 2) == 2
    print(RANK, blc.encode(SOURCE), prove(SOURCE))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
