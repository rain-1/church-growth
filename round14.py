"""Replay the transformation, stage and cancellation certificates."""

import sys
from pathlib import Path

import balance41
import orbit41
import round6
import round10
import round11
import round13
import stages41
import transform41
from continue40 import write

LEDGER = Path("results/round14.csv")


def new_rules(g):
    for name, module in (("balance", balance41), ("orbit", orbit41)):
        if (rule := module.decide(g)) and all(round6.point(g, n) for n in range(2)):
            return "yes", name + "-" + rule, 2, ()
    for name, module in (("actions", transform41), ("stages", stages41)):
        if result := module.decide(g):
            k, params = result
            if all(round6.point(g, n) for n in range(k)):
                return "yes", name, k, params


def proves(g, t, r, k, p):
    if r in ("actions", "stages") or r.startswith(("balance-", "orbit-")):
        return t == "yes" and new_rules(g) == (t, r, k, p)
    return round13.proves(g, t, r, k, p)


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
            round10.publish(data, "round14")
            write(LEDGER.parent, "cases41.csv", round11.original_cases())
