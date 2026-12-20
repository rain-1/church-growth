"""Replay the guarded applications, composition rules and parity proofs."""

import sys
from pathlib import Path

import compose41
import guard41
import hybrid41
import round6
import round10
import round11
import round12
import wordrank41
from continue40 import write

LEDGER = Path("results/round13.csv")


def new_rules(g):
    if v := wordrank41.decide(g):
        return "no", "word-rank", *v
    if v := guard41.decide(g):
        k, p = v
        return "no", "guard-probe" if p[0] else "guard", k, p
    if (p := compose41.decide(g)) and all(round6.point(g, n) for n in (0, 1)):
        return "yes", "words", 2, p
    if (p := hybrid41.decide(g)) and all(round6.point(g, n) for n in range(4)):
        return "yes", "mixed", 4, p


def proves(g, t, r, k, p):
    if r in ("guard", "guard-probe"):
        if t != "no" or len(p) != 5:
            return False
        probes, cuts, cap, mod, delay = p
        return (r == "guard-probe") == bool(probes) and guard41.check(g, k, cap, mod, delay) == (
            probes,
            cuts,
        )
    if r == "word-rank":
        return t == "no" and wordrank41.decide(g) == (k, p)
    if r == "words":
        return (
            t == "yes"
            and k == 2
            and compose41.decide(g) == p
            and all(round6.point(g, n) for n in range(k))
        )
    if r == "mixed":
        return (
            t == "yes"
            and k == 4
            and hybrid41.verify(g, p)
            and all(round6.point(g, n) for n in range(k))
        )
    return round12.proves(g, t, r, k, p)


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
            round10.publish(data, "round13")
            write(LEDGER.parent, "cases41.csv", round11.original_cases())
