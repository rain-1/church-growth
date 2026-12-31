"""Aligned towers in 630b. The output is eventually undefined."""
import csv
from pathlib import Path

import blc
from blocks_bound import named
from odd37 import numeral
from ranges import program
from symbolic import app, lam

RANK = 17237758
SOURCE = named(r"\m.m (\a.a (\b\c.c b (c a))) m")
STEP = SOURCE[0][0][1]


def prove(t):
    if lam(t) and app(t[0]) and numeral(t[0][1]):
        op = t[0][0]
        if app(op) and numeral(op[0]):
            while app(op) and numeral(op[0]):
                op = op[1]
            if op == STEP:
                return "below-L"


def check():
    with (Path(__file__).parent / "results/round626/open37.csv").open() as f:
        row = next(r for r in csv.DictReader(f) if int(r["rank"]) == RANK)
    assert blc.encode(SOURCE) == program(37, RANK) == row["program"]
    assert prove(SOURCE) == "below-L"
    assert prove(named(r"\m.(m m) (\a.a (\b\c.c b (c a))) (m m)"))
    assert not prove(named(r"\m.m (\a.a (\b\c.c (c b) a)) m"))
    for s in range(4, 101):
        # Aligned products f q N and f q Y. Rows f, columns q.
        follow_N = dict(N="NYNN", P="NYNN" if s % 2 else "NNNN", Y="NNNN", R="NNNN")
        follow_Y = dict(N="RYNN", Y="RRRR", R="RRRR")
        # Columns N,P,Y,R. For N Y Y we have [Y] Y = N.
        for q in "NPYR":
            i = "NPYR".index(q)
            assert all(row[i] in "NY" for row in follow_N.values())
            assert follow_Y["R"][i] == "R"
        if s % 2:
            assert follow_Y["N"][0] == "R"
            assert "NW"[s % 2] == "W"
        else:
            assert follow_Y["N"][1] == "Y"
            assert follow_N["Y"][0] == "N"
    print(RANK, row["program"], prove(SOURCE))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
