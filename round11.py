"""Search, verify or publish the next set of tower and divergence proofs."""

import csv
import sys
from pathlib import Path

import drain41
import induct41
import levels41
import odd41
import round6
import round9
import round10
import strict41
from continue40 import write

LEDGER = Path("results/round11.csv")


def new_rules(g):
    if (rule := drain41.decide(g)) and all(round6.point(g, n) for n in (0, 1)):
        return "yes", "drain-" + rule, 2, ()
    if v := levels41.decide(g):
        t, k, params = v
        if t == "no" or all(round6.point(g, n) for n in (0, 1)):
            return t, "levels", k, params
    if odd41.eta_obstruction(g):
        return "no", "eta-obstruction", 3, ()
    if v := strict41.decide(g):
        return "no", *v


def observations(g, k, p):
    """Check the recorded starts, independent of which one search finds first."""
    if k < 2 or len(p) not in (2, 3) or not all(0 <= start <= k for start in p[1:]):
        return False
    towers = list(induct41.towers(g[0]))
    if not 0 <= p[0] < len(towers):
        return False
    parity = (None,) if len(p) == 2 else (0, 1)
    if len(p) == 3 and (p[1] % 2, p[2] % 2) != parity:
        return False
    # Failed speculative observations can spend different amounts of fuel
    # under different CPython recursion guards. Require the exact same proof.
    old = sys.getrecursionlimit()
    try:
        for limit in (2000, 10000):
            sys.setrecursionlimit(limit)
            try:
                if all(
                    induct41.check(g, towers[p[0]], s, k, a)
                    for s, a in zip(p[1:], parity, strict=True)
                ):
                    return True
            except (RecursionError, induct41.Limit):
                pass
    finally:
        sys.setrecursionlimit(old)
    return False


def proves(g, t, r, k, p):
    if r == "observations":
        return t == "yes" and all(round6.point(g, n) for n in range(k)) and observations(g, k, p)
    if r.startswith("drain-") or r in ("levels", "eta-obstruction", "strict", "strict-probe"):
        return new_rules(g) == (t, r, k, p)
    return round9.proves(g, t, r, k, p)


def rows():
    return round10.rows(LEDGER)


def original_cases():
    """Preserve round 6 numbering as the frontier shrinks."""
    yield ["case", "reduct", "programs", "always", "round", "proof", "input", "parameters"]
    proofs = {}
    for ledger in sorted(LEDGER.parent.glob("round[0-9]*.csv")):
        i = int(ledger.stem.removeprefix("round"))
        if i < 6:
            continue
        with ledger.open() as stream:
            for r in csv.DictReader(stream):
                if len(r["reduct"]) == 41 and r["always"] != "open":
                    assert r["reduct"] not in proofs
                    proofs[r["reduct"]] = [r["always"], i, r["proof"], r["input"], r["parameters"]]
    for r in round6.rows():
        yield [
            r["case"],
            r["reduct"],
            r["programs"],
            *proofs.pop(r["reduct"], ["open", "", "", "", ""]),
        ]
    assert not proofs


if __name__ == "__main__":
    assert __debug__
    sys.setrecursionlimit(10000)
    if sys.argv[1:] == ["cases"]:
        write(LEDGER.parent, "cases41.csv", original_cases())
    elif sys.argv[1:2] == ["collect"]:
        round10.collect(sys.argv[2:], LEDGER, new_rules, proves)
    else:
        data = rows()
        round10.verify(data, proves)
        if sys.argv[1:] == ["publish"]:
            round10.publish(data, "round11")
