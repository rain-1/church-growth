"""Replay the return tables, reversal induction and two forced words."""

import sys
from pathlib import Path

import oddloop41
import returns41
import round6
import round10
import round11
import round15
from continue40 import write

LEDGER = Path("results/round16.csv")


def new_rules(g):
    for rule, k in returns41.towers(g):
        if all(round6.point(g, n) for n in range(k)):
            return "yes", "return-" + rule, k, ()
    if returns41.history(g) and all(round6.point(g, n) for n in range(2)):
        return "yes", "return-history", 2, ()
    if oddloop41.reject(g):
        return "no", "return-feedback", 3, ()
    if rule := returns41.forced(g):
        return "no", "return-" + rule, 3, ()


def proves(g, t, r, k, p):
    if r.startswith("return-"):
        return new_rules(g) == (t, r, k, p)
    return round15.proves(g, t, r, k, p)


def rows():
    return round10.rows(LEDGER)


if __name__ == "__main__":
    assert __debug__
    sys.setrecursionlimit(3000)
    if sys.argv[1:2] == ["collect"]:
        round10.collect(sys.argv[2:], LEDGER, new_rules, proves)
    else:
        data = rows()
        round10.verify(data, proves)
        if sys.argv[1:] == ["publish"]:
            round10.publish(data, "round16")
            write(LEDGER.parent, "cases41.csv", round11.original_cases())
