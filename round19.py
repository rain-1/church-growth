"""Find a missing input with Lambweh's through-50 closed index. Report 166."""

import sys
from pathlib import Path

import blc
import head_stack
import round5
import round10
import round18
import tier35
from atlas import numeral
from symbolic import app, free, lam, replace

LEDGER = Path("results/round19.csv")


def eta(t):
    if type(t) == int:
        return t
    u = tuple(map(eta, t))
    if lam(u) and app(u[0]) and u[0][1] == 0 and not free(u[0][0]):
        return replace(u[0][0], 0)
    return u


def targets(f, n, use_eta):
    """Eta is safe for the existence of a beta-normal form of F C_n only."""
    t = f, numeral(n)
    seen = set()
    for u in head_stack.trace(t, 4):
        if use_eta:
            u = eta(u)
        for v in (u, round18.shrink(u)):
            for kind, t in round18.queries(v):
                b = blc.encode(t)
                if len(b) <= 50 and (kind, b) not in seen:
                    seen.add((kind, b))
                    yield kind, b


def search(db, f):
    for use_eta in (0, 1):
        for n in range(3):
            for mode, b in targets(f, n, use_eta):
                if db.lookup(b)[mode] == "diverge":
                    return (
                        "no",
                        "sweep-" + mode,
                        n,
                        (int("1" + blc.encode(f), 2), use_eta, int("1" + b, 2)),
                    )


def proves(db, g, t, r, k, p):
    if t != "no" or r not in {"sweep-full", "sweep-head"} or not 0 <= k <= 2:
        return False
    if len(p) != 3 or p[1] not in (0, 1) or min(p[0], p[2]) < 2:
        return False
    try:
        f = blc.parse(bin(p[0])[3:])
    except ValueError:
        return False
    b = bin(p[2])[3:]
    mode = r[6:]
    return (
        tier35.simplify(f) == g
        and (mode, b) in targets(f, k, p[1])
        and db.lookup(b)[mode] == "diverge"
    )


def index():
    return round18.Index(church=None, through50=True, swarm=None)


def main():
    assert __debug__
    with index() as db:

        def check(*args):
            return proves(db, *args)

        if sys.argv[1:] == ["collect"]:
            sources = {
                b: blc.parse(s) for _, b, _, _, _, s in list(round5.remaining())[1:]
            }

            def find(g):
                return search(db, sources[blc.encode(g)])

            round10.collect([], LEDGER, find, check)
        else:
            data = round10.rows(LEDGER)
            round10.verify(data, check)
            if sys.argv[1:] == ["publish"]:
                round10.publish(data, "round19")


if __name__ == "__main__":
    main()
