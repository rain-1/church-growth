"""Parameterized primitive recursive orbit rules. See note 674."""
import csv

import blc
from blocks_bound import named
from symbolic import app, lam


def core(t):
    """Strip nested numerical clocks above the step and keep the exact operands."""
    if not lam(t):
        return None

    def clock(x):
        return x == 0 or app(x) and clock(x[0]) and clock(x[1])

    u = t[0]
    args = []
    while app(u) and not clock(u[0]):
        args.append(u[1])
        u = u[0]
    if not app(u):
        return None
    while app(u) and clock(u[0]):
        u = u[1]
    return u, tuple(reversed(args))


def templates():
    # One timer in every pattern. In the actual 32-bit queue several are doubled.
    result = {}
    for j, tail in enumerate((
        r"(\a\b.a D a) m",
        r"(\a.a (\b\c\d.a c)) m",
        r"(\a.a (\b\c.c (c a))) m",
        r"(\a.a (\b\c.a (\d.b))) m",
        r"(\a.a (\b.m (\c\d.b))) m",
        r"(\a.a (\b.b (\c.b)) m) m",
        r"(\a.a (\b\c.c a)) m",
        r"(\a.a (\b\c.a c)) m",
        r"(\a.a (\b.b (\c.a))) m",
        r"(\a.a (\b.a (\c.b))) m",
        r"(\a.a m K) m",
        r"(\a.a K m) m",
        r"(\a.a m) (\a\b.b a) m",
        r"(\a.a m) (\a.a (\b.a)) m",
        r"(\a.m a) (\a.a (\b.a)) m",
        r"D (\a\b.m) m",
        r"D (\a\b\c.c) m",
        r"(\a.a m) K m",
        r"(\a\b.b (b a)) (\a.m) m",
        r"(\a\b.b a) (\a.m) m",
        r"(\a\b.b (b (\c.a))) m m",
        r"(\a\b.a (b (\c.b))) m m",
        r"(\a\b.b a (\c.b)) m m",
        r"(\a\b.a b (\c.b)) m m",
        r"(\a\b.b (\c.b) a) m m",
        r"(\a\b.b (\c.a)) m m",
        r"(\a.a (\b\c.a)) m m",
    ), 26):
        pattern = core(named(r"\m.m " + tail))
        if pattern is None or pattern in result:
            raise ValueError(j)
        result[pattern] = j
    return result


RULES = templates()
LAST = named(r"(\m.m m) (\m\a.a m a (\b.a))")


def rule(t):
    return 53 if t == LAST else RULES.get(core(t))


def classify(t):
    if rule(t):
        return "primitive"


def check():
    from atlas import numeral
    from normal_size import trees

    with open("results/size670/rivals.csv") as f:
        rows = [blc.parse(r["program"]) for r in csv.DictReader(f) if r["bits"] == "32"]
    for i in range(26, 54):
        assert rule(rows[i-1]) == i, i
    assert rule(named(r"\m.m m (m (\a\b.b a (\c.b))) m m")) == 48
    assert rule(named(r"\m.m (\a\b.b a (\c.a)) m m")) is None

    # Compare literal reductions against orbit predictions, retaining constants.
    def k(x):
        return (x,)  # x closed

    r = named(r"\a\b.b a")
    h = named(r"\a\c.c (c a)")
    for n in range(2, 8):
        m = numeral(n)
        x, y = m, m
        for _ in range(1, n):
            x = h, x
        for _ in range(1, n*n):
            y = r, y
        table = (1, 2, 0)
        for _ in range(1, n):
            v = 1
            for _ in range(n):
                v = table[v]
            table = (v, 2, 0)
        for j, target in (
            (28, x), (31, k(m) if n % 2 else m), (32, y),
            (40, k(m) if n % 2 else m), (47, k(m) if n % 2 else (m, m)),
            (48, (m, k(m), k(k(m)))[table[0]]),
            (49, k(m) if n % 2 else m), (50, m), (53, m),
        ):
            if n > 3 and j in (31, 40, 47):
                continue  # Avoid materializing M M or running n**n calls
            assert trees((rows[j-1], m)).bits == trees(target).bits, (j, n)
    print("674 passed 28 source checks, clock variants and finite orbit reductions")


if __name__ == "__main__":
    check()
