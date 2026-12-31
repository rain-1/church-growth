"""Three wrapper inductions at 37 bits. See report 624."""
import csv
from functools import cache
from pathlib import Path

import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from symbolic import app, lam

SOURCE = {
    17784984: named(r"\m.m (\a\b.a (\c.b) b a) m m"),
    18890742: named(r"(\x.x (x x)) (\a\b.b a (a (\c.b)))"),
    18891023: named(r"(\x.x (x x)) (\a\b.a b a (\c.b))"),
}
STEP = SOURCE[17784984][0][0][0][1]
H = SOURCE[18891023][1]
G = SOURCE[18890742][1]


def family(t):
    if t in (SOURCE[18890742], (G, (G, G))):
        return "strict"
    if lam(t):
        v = t[0]
        while app(v):
            if v[0] in (SOURCE[18890742], (G, (G, G))) and homogeneous(v[1]):
                return "strict"
            v = v[0]
    if t in (SOURCE[18891023], (H, (H, H))):
        return "rings"
    if not (lam(t) and app(t[0]) and app(t[0][0])):
        return
    (f, seed), read = t[0]
    # The counter must be at most each of the initial numeral indices.
    if (app(f) and f[1] == STEP and homogeneous(f[0])
            and homogeneous(seed) and homogeneous(read)
            and (f[0] == 0 or f[0] == seed == read)):
        return "powers"


def prove(t):
    if family(t):
        return "below-L"


def K(x):
    return ("K", x)


def wrapped(x):
    return type(x) is tuple and x[0] == "K"


class Cycle(Exception):
    pass


def low():
    """0 is a long numeral, +i a bare level, -i an arbitrary long power."""
    active = []

    @cache
    def product(x, y):
        if (x, y) in active:
            raise Cycle
        active.append((x, y))
        try:
            if wrapped(x):
                return x[1]
            if x == 0:
                return y if wrapped(y) else -abs(y)
            if x < 0:
                # A cycle must be reached on a compulsory step.
                for _ in range(8):
                    z = product(-x, y)
                    if z == y:
                        return z
                    y = z
                raise AssertionError((x, y))
            if x == 1:
                return product(y, 0)
            return product(product(product(x-1, K(y)), y), x-1)
        finally:
            active.pop()

    def attempt(x, y):
        try:
            return str(product(x, y))
        except Cycle:
            return "."

    columns = (0, 1, -1, 2, -2, 3, -3, 4, -4)
    return {i: " ".join(attempt(i, j) for j in columns) for i in (*columns[1:],5)}


def ring(residue):
    """Finite prefix for 18891023 at all counts >= 9, reduced modulo six."""
    active = []
    h = "H"

    @cache
    def product(x, y):
        if (x, y) in active:
            raise Cycle
        active.append((x, y))
        try:
            if wrapped(x):
                return x[1]
            if x == h:
                return ("H", y)
            if type(x) is tuple and x[0] == "H":
                u = x[1]
                return product(product(product(u, y), u), K(y))
            if type(x) is tuple and x[0] == "P":
                z = y
                for _ in range(9):
                    z = product(x[1], z)
                back = z
                try:
                    for _ in range(6):
                        back = product(x[1], back)
                except Cycle as exc:
                    raise AssertionError("cycle only on optional step") from exc
                assert z == back
                for _ in range((residue-9) % 6):
                    z = product(x[1], z)
                return z
            if x in (0,-1):
                if wrapped(y):
                    return y
                if y in (0,-1):
                    return -1
                assert x == 0 and type(y) is int and y > 0
                return ("P", y)
            return product(product(product(x-1, y), x-1), K(y))
        finally:
            active.pop()

    row = []
    for i in range(4,10):
        try:
            row.append(product(i, K(h)))
        except Cycle:
            row.append(".")
            break
    return row


def route(i):
    """Residual spine of a numeral probe at height i >= 9."""
    assert i >= 9
    m = i
    while m > 2 and not m % 2:
        m //= 2
    if m == 2:
        return "power"
    j = m // 2
    h = i-j-1
    assert h >= 4 and j-1+4 <= i
    return "diverges"


def check():
    with (Path(__file__).parent / "results/round620/open37.csv").open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f)}
    for k, t in SOURCE.items():
        assert blc.encode(t) == program(37, k) == rows[k]["program"]
        assert prove(t) == "below-L"
        print(k, family(t))
    rows = low()
    assert rows == {
        1: '0 0 0 -1 -1 -2 -2 -3 .',
        -1: '0 0 0 0 0 0 0 0 .',
        2: '-1 -1 -1 . . -1 . . .',
        -2: '-1 -1 -1 . . -1 . . .',
        3: '-2 0 0 -2 -2 -2 . . .',
        -3: '-2 -2 -2 -2 -2 -2 . . .',
        4: '-3 -3 0 -1 -1 . . . .',
        -4: '. . . . . . . . .',
        5: '-4 . -4 . . . . . .',
    }
    for i, row in rows.items():
        print(i, ":", row)
    h = "H"
    k = K(K(h))
    tail = [h, k, h, k, h]
    rings = [[(h,K(K(k)))]+tail, [3, "."], ["."],
             [K(K(3)), 3, 5, k, h, h], [3]+tail, [K(3)]+tail]
    for r, row in enumerate(rings):
        assert ring(r) == row
        print("ring", r, row)
    for i in range(9, 5000):
        assert (route(i) == "power") == (i & (i-1) == 0)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
