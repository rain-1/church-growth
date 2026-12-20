"""Source-aware replay for the strict Church census. Notes 154-156."""

import sys
from pathlib import Path

import blc
import blocks41
import numerals
import origin41
import round5
import round6
import round10
import round16
import tier35

LEDGER = Path("results/round17.csv")


def new_rules(f, g):
    # The source itself is part of the proof. A leading 1 retains BLC zeros.
    p = (int("1" + blc.encode(f), 2),)
    if (r := blocks41.family(g)) and all(round6.point(g, n) for n in range(2)):
        return "yes", "source-" + r, 2, p
    for v in origin41.variants(f):
        for t in origin41.cores(v):
            if r := origin41.divergent(t):
                return "no", "source-" + r, 0, p
        if r := origin41.compressed(v):
            return "yes", "source-" + r, 0, p
        if origin41.positive(v):
            return "yes", "source-positive", 0, p
    if origin41.exposed(f):
        return "yes", "source-protect", 0, p
    if blocks41.fixed_seed(f):
        return "yes", "source-seed", 0, p
    for n in (0, 1, 2):
        if numerals.concrete(f, n, 5000) is False:
            return "no", "source-shape", n, p


def proves(g, t, r, k, p):
    if r.startswith("source-"):
        if len(p) != 1 or p[0] <= 1:
            return False
        try:
            f = blc.parse(bin(p[0])[3:])
        except ValueError:
            return False
        return tier35.simplify(f) == g and new_rules(f, g) == (t, r, k, p)
    return round16.proves(g, t, r, k, p)


def rows():
    return round10.rows(LEDGER)


def collect(parts):
    sources = {b: blc.parse(s) for _, b, _, _, _, s in list(round5.remaining())[1:]}

    def search(g):
        return new_rules(sources[blc.encode(g)], g)

    round10.collect(parts, LEDGER, search, proves)


if __name__ == "__main__":
    assert __debug__
    sys.setrecursionlimit(3000)
    if sys.argv[1:2] == ["collect"]:
        collect(sys.argv[2:])
    else:
        data = rows()
        round10.verify(data, proves)
        if sys.argv[1:] == ["publish"]:
            round10.publish(data, "round17")
