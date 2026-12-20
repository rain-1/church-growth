"""Cross-project proof transfer from the exact Lambweh closed-term index."""

import os
import sys
from pathlib import Path

import blc
import head_stack
import origin41
import round5
import round10
import round17
import tier35
from arithmetic import I
from atlas import numeral
from symbolic import app, lam, replace

LEDGER = Path("results/round18.csv")
LAMBWEH = Path(
    os.environ.get("LAMBWEH", Path(__file__).resolve().parent.parent / "lambweh")
)
sys.path.append(str(LAMBWEH))
from lookup import Index


def queries(t):
    # Rename all free atoms to one rigid name and close it under a lambda.
    # An applied lambda is never opened until its operand has been supplied.
    if lam(t):
        yield from queries(replace(t[0], 0))
        return
    h, args = head_stack.split(t)
    if type(h) == int:
        for a in args:
            yield from queries(a)
        return
    if origin41.models.free(t):
        yield "full", (t,)
    else:
        yield "full", t
    while app(t):
        t = t[0]
        if app(t) and not origin41.models.free(t):
            yield "head", t


def targets(f, n, probe):
    t = f, numeral(n)
    if probe:
        t = (t, I), I
    seen = set()
    for u in head_stack.trace(t, 4):
        for v in (u, shrink(u)):
            for kind, t in queries(v):
                b = blc.encode(t)
                if len(b) <= 44 and (kind, b) not in seen:
                    seen.add((kind, b))
                    yield kind, b


def shrink(u):
    for _ in range(12):
        v = origin41.shrink(u)
        if v == u:
            break
        u = v
    return u


def refuted(index, kind, b):
    # Use only the published closed corpus. No contributed overlays.
    row = index.lookup(b)
    return row[kind] == "diverge"


def new_rules(f, g, index):
    source = int("1" + blc.encode(f), 2)
    for n in (0, 1, 2):
        for probe in (0, 1):
            for kind, b in targets(f, n, probe):
                if refuted(index, kind, b):
                    return "no", "closed-" + kind, n, (source, probe, int("1" + b, 2))


def proves(index, g, t, r, k, p):
    if not r.startswith("closed-"):
        return round17.proves(g, t, r, k, p)
    if t != "no" or len(p) != 3 or p[1] not in (0, 1) or not 0 <= k <= 2:
        return False
    source, probe, target = p
    if min(source, target) < 2:
        return False
    kind = r[7:]
    b = bin(target)[3:]
    try:
        f = blc.parse(bin(source)[3:])
    except ValueError:
        return False
    return (
        tier35.simplify(f) == g
        and (kind, b) in targets(f, k, probe)
        and refuted(index, kind, b)
    )


def rows():
    return round10.rows(LEDGER)


def main():
    assert __debug__
    with Index(church=None) as index:

        def check(*args):
            return proves(index, *args)

        if sys.argv[1:2] == ["collect"]:
            sources = {
                b: blc.parse(s) for _, b, _, _, _, s in list(round5.remaining())[1:]
            }

            def search(g):
                return new_rules(sources[blc.encode(g)], g, index)

            round10.collect([], LEDGER, search, check)
        else:
            data = rows()
            round10.verify(data, check)
            if sys.argv[1:] == ["publish"]:
                round10.publish(data, "round18")


if __name__ == "__main__":
    main()
