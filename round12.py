"""Two-argument proofs and the twelfth frontier pass."""

import sys
from pathlib import Path

import arrows41
import levels41
import nested41
import parity41
import pull41
import round6
import round10
import round11
import spine41
from continue40 import write

LEDGER = Path("results/round12.csv")


def new_rules(g):
    if v := spine41.decide(g):
        return "no", "spine", *v
    if p := parity41.decide(g):
        rule = "parity"
    elif v := arrows41.decide(g):
        _, split, right = v
        rule = "right" if right else "arrow"
        p = (split,)
    elif v := pull41.decide(g):
        rule, p = v
    else:
        if v := nested41.decide(g):
            k, p = v
            return "no", "nested-probe" if p[0] else "nested", k, p
        return
    if all(round6.point(g, n) for n in (0, 1)):
        return "yes", rule, 2, p


def proves(g, t, r, k, p):
    if r == "spine":
        return t == "no" and spine41.decide(g) == (k, p)
    if r in ("parity", "arrow", "right", "pull-levels", "pull-observe"):
        if t != "yes" or k != 2 or not all(round6.point(g, n) for n in (0, 1)):
            return False
        if r == "parity":
            return parity41.decide(g) == p
        if r in ("arrow", "right"):
            return p in ((0,), (1,)) and all(
                arrows41.prove(g, 2, parity, r == "right")
                for parity in ((0, 1) if p[0] else (None,))
            )
        if not p:
            return False
        for j, term in enumerate(pull41.rewrites(g[0])):
            if j == p[0]:
                if r == "pull-levels":
                    return levels41.decide((term,)) == ("yes", 2, p[1:])
                return round11.observations((term,), 2, p[1:])
        return False
    if r in ("nested", "nested-probe"):
        if t != "no" or len(p) != 3 or k not in (2, 3, 4):
            return False
        probes, i, mode = p
        return (
            0 <= i < len(nested41.tables())
            and mode in (0, 1)
            and (r == "nested-probe") == bool(probes)
            and nested41.check(g, k, nested41.tables()[i], mode) == probes
        )
    return round11.proves(g, t, r, k, p)


def rows():
    return round10.rows(LEDGER)


if __name__ == "__main__":
    assert __debug__
    sys.setrecursionlimit(10000)
    if sys.argv[1:2] == ["collect"]:
        round10.collect(sys.argv[2:], LEDGER, new_rules, proves)
    else:
        data = rows()
        round10.verify(data, proves)
        if sys.argv[1:] == ["publish"]:
            round10.publish(data, "round12")
            write(LEDGER.parent, "cases41.csv", round11.original_cases())
