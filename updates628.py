"""The fourth-step reset in report 628. The bound runs in the other direction."""
import csv
from pathlib import Path

import blc
from blocks_bound import named
from proof37 import homogeneous
from ranges import program
from symbolic import app, lam

RANK = 17237920
STEP = named(r"\x.x (\b\c.c (c b) x)")
SOURCE = named(r"\m.m (\x.x (\b\c.c (c b) x)) m")


def method(t):
    """Fixed update, independently chosen pure clocks and pure seed."""
    if not (lam(t) and app(t[0]) and homogeneous(t[0][1])):
        return
    op = t[0][0]
    if not (app(op) and homogeneous(op[0])):
        return
    while app(op) and homogeneous(op[0]):
        op = op[1]
    if op == STEP:
        return RANK


def prove(t):
    if method(t):
        return "above-Clock-partial"


def repeat(mapping, x, count):
    """Finite class iterator. Exact fast-forwarding on repeated tags."""
    seen, order = {}, []
    while count:
        if x in seen:
            period = len(order)-seen[x]
            return order[seen[x]+count%period]
        seen[x] = len(order)
        order.append(x)
        x = mapping[x]
        count -= 1
    return x


def parity(s):
    """Reconstruct the numerical return classes for this even seed."""
    assert s >= 8 and s % 2 == 0
    div = s%3 == 0
    # N numeral, P power of A, Y = A^i M, V = A^i U, W = B^j M, Z = B^j U.
    v1 = {"N": "Y", "Y": "N"}
    w = {"N": "P", "P": "N"}
    z1 = {"N": "V", "V": "P", "P": "N"}
    z = {"N": "P" if div else "N", "P": "N"}
    e1 = {"N": "W", "W": "Y", "Y": "N"}
    e2 = {"N": "N" if div else "W", "W": "N"}
    d = {"P": "N", "N": "Z", "Z": "V" if div else "P", "V": "P"}

    for t in (s, s**2, s**3):
        q = t*t
        assert repeat(v1, "N", q) == "N"
        assert repeat(w, "N", q) == "N"
        assert repeat(w, "P", q) == "P"
        assert repeat(z1, "P", q) == z["N"]
        assert repeat(z, "P", q) == z["N"]
        assert repeat(z, "N", q) == "N"
        base = repeat(z1, "N", q)
        assert base == ("N" if div else "V")
        assert repeat({"N": base, "V": "N"}, "N", q) == "N"
        assert repeat(e1, "N", q) == e2["N"]
        assert repeat(e2, "N", q) == "N"

    # E1 B = D^[s*s] U. Count T payments including the first one.
    q = s*s
    period = 4 if div else 3
    assert (q + period-1)//period >= q//4
    x = repeat(d, "P", q)
    assert x == ("P" if div else "N")
    # Traverse E1 E1, E2 E1, E2 E2, ..., E_s E_(s-1) by E_j x M.
    for i in range(2, 2*s):
        j = i//2
        y = "N" if x == "P" or j >= 3 else e1[x] if j == 1 else e2[x]
        x = {"N": "N", "W": "P"}[y]
    assert x == "N"


def check():
    path = Path(__file__).parent / "results/round626/open37.csv"
    with path.open() as f:
        rows = {int(r["rank"]): r for r in csv.DictReader(f)}
    assert blc.encode(SOURCE) == rows[RANK]["program"] == program(37, RANK)
    assert prove(SOURCE) == "above-Clock-partial"
    for s in range(8, 151):
        assert s*s//2-s >= s and s*s//3 >= s+1
        assert 2**((s*s-1)//2) > s*s
        assert s*s-1 >= s+1 and 2*s >= s+4
        if s%2:
            assert (s*s-3)%2 == 0
            assert repeat({"N": "P", "P": "N"}, "N", s*s) == "P"
        else:
            parity(s)
    print(RANK, blc.encode(SOURCE), prove(SOURCE))
    print("Fourth-step reset, odd obstruction and lower-bound counts checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
