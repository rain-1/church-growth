"""Replay the three argument orders and coupled offset induction."""

import sys
from pathlib import Path

import packets41
import round6
import round10
import round11
import round14
from continue40 import write

LEDGER = Path("results/round15.csv")


def new_rules(g):
    if result := packets41.decide(g):
        verdict, _, k, _ = result
        if verdict == "no" or all(round6.point(g, n) for n in range(k)):
            return result


def proves(g, t, r, k, p):
    if r.startswith("packet-"):
        return new_rules(g) == (t, r, k, p)
    return round14.proves(g, t, r, k, p)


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
            round10.publish(data, "round15")
            write(LEDGER.parent, "cases41.csv", round11.original_cases())
