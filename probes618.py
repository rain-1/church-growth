"""Two probes, a strict product table and a projection cycle. See report 618."""
from functools import cache
import csv
from pathlib import Path

import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from symbolic import app, lam

TEXT = {
    17784602: r"\m.m (\a\b.a (b a) (\c.b)) m m",
    17784619: r"\m.m (\a\b.b a a (\c.b)) m m",
    18890957: r"(\x.x (x x)) (\m\a.m (a a) (\b.m))",
    18891179: r"(\x.x (x x)) (\m\a.m (\b.b a) m)",
    18891514: r"(\x.x (x x)) (\m.m (\a\b.m (a b)))",
    18904729: r"(\x.x x x) (\m.m (\a\b.m (a b)))",
}
SOURCE = {k: named(t) for k, t in TEXT.items()}
H = SOURCE[18891514][1]
STEP = {k: SOURCE[k][0][0][0][1] for k in (17784602, 17784619)}


def tree(t):
    return t == H or app(t) and tree(t[0]) and tree(t[1])


def family(t):
    if t == SOURCE[18891179]:
        return "history"
    # A closed application tree of H, explicit or let-bound.
    if tree(t) or app(t) and t[1] == H and lam(t[0]) and homogeneous(t[0][0]):
        return "composition"
    if t == SOURCE[18890957]:
        return "three"
    if not (lam(t) and app(t[0]) and app(t[0][0])):
        return
    (f, seed), read = t[0]
    if not (app(f) and homogeneous(f[0]) and homogeneous(seed)):
        return
    while app(f) and homogeneous(f[0]):
        f = f[1]
    if f == STEP[17784619] and homogeneous(read):
        return "saturated"
    if f == STEP[17784602] and read == seed:
        return "diagonal"


def prove(t):
    if family(t) == "history":
        return "below-B"
    if family(t):
        return "below-L"


def diagonal(residue, level):
    """Finite demand derivation at all s >= 8 with prescribed residue mod 6.

    0 denotes M, positive integers are X levels, -1 is an arbitrary
    large numeral. K wraps and P is exactly s copies of a positive level.
    """
    if not 0 <= residue < 6 or level < 1:
        raise ValueError
    active = []

    class Cycle(Exception):
        pass

    @cache
    def product(x, y):
        if (x, y) in active:
            raise Cycle(active[active.index((x, y)):])
        active.append((x, y))
        if type(x) is tuple and x[0] == "K":
            z = x[1]
        elif type(x) is tuple and x[0] == "P":
            assert x[1] > 0
            z = y
            for _ in range(8):
                z = product(x[1], z)
            check = z
            try:
                for _ in range(6):
                    check = product(x[1], check)
            except Cycle as exc:
                raise AssertionError("cycle only in optional steps") from exc
            assert check == z
            for _ in range((residue-8) % 6):
                z = product(x[1], z)
        elif x <= 0:
            if type(y) is int and y <= 0:
                z = -1
            elif type(y) is tuple and y[0] == "K":
                z = y
            else:
                assert x == 0 and type(y) is int and y > 0
                z = ("P", y)
        else:
            z = product(product(x-1, product(y, x-1)), ("K", y))
        active.pop()
        return z

    try:
        product(level, level)
    except Cycle as exc:
        return exc.args[0]
    finally:
        product.cache_clear()


def check():
    with (Path(__file__).parent / "results/round614/open37.csv").open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f)}
    for k, t in SOURCE.items():
        assert blc.encode(t) == program(37, k) == rows[k]["program"]
        assert prove(t) == ("below-B" if k == 18891179 else "below-L")
        print(k, family(t))
    for r, level in enumerate((3, 0, 5, 3, 6, 5)):
        if level:
            cycle = diagonal(r, level)
            assert cycle and (1, ("K", 3 if r == 4 else 2)) in cycle
            print("residue", r, "diagonal", level, "loop", cycle)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
