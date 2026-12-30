"""A grammar of nonerasing operators that protect a probe. Report 520."""
from functools import cache

from guard503 import _guard, _nonerasing
from negative42 import free
from screen37 import simplify
from symbolic import I, app, lam

N, J, E, S, U = "number", "identity", "expression", "sealed", "unknown"


class Stop(Exception):
    pass


def search(t, cutoff=1, budget=1600, *, transfer=True):
    """E closes under application. S is the subclass guarding its first input."""
    if cutoff < 1 or not _nonerasing(t):
        return None

    def spend():
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Stop

    @cache
    def read(b, env):
        spend()
        if type(b) == int:
            return env[b]
        if app(b):
            return act(read(b[0], env), read(b[1], env))
        if b == I:
            return J
        return "abs", b[0], tuple(v if i in free(b) else U for i, v in enumerate(env))

    def via(b, env, i=0):
        # A z X. A may mention only older variables. X can also mention z.
        if lam(b):
            return via(b[0], env, i + 1)
        if app(b):
            if app(b[0]) and b[0][1] == i:
                a = b[0][0]
                if all(j > i for j in free(a)) and all(j >= i for j in free(b[1])):
                    if fits(read(a, (U,) * (i + 1) + env), E):
                        return True
            return via(b[0], env, i) or via(b[1], env, i)
        return False

    @cache
    def fits(v, q):
        spend()
        if v == q:
            return True
        if q == N or v == U:
            return False
        if v in (N, J, S):
            return q == E
        if v[0] == "power":
            return fits(v[1], q)
        if v[0] == "abs":
            b, env = v[1:]
            if _guard(b, 0, True, False, float("-inf")) or (transfer and via(b, env)):
                return fits(read(b, (E,) + env), E)
        return False

    @cache
    def act(a, b):
        spend()
        if a == J:
            return b
        if a[0] == "abs":
            return read(a[1], (b,) + a[2])
        if a == N:
            if b in (N, J) or b[0] == "power":
                return b
            return "power", b
        if a[0] == "power":
            f = a[1]
            for i in range(cutoff + 1):
                for q in (S, N, E):
                    if fits(b, q) and fits(act(f, q), q):
                        return q
                if i < cutoff:
                    b = act(f, b)
        if a in (E, S) and fits(b, E):
            return E
        return U

    try:
        return fits(act(read(t, ()), N), S)
    except (Stop, RecursionError):
        return None
    finally:
        read.cache_clear()
        act.cache_clear()
        fits.cache_clear()


def prove(b, **opts):
    if free(b):
        raise ValueError("closed sources only")
    for t in dict.fromkeys((b, simplify(b))):
        for u in (1, 4):
            if search(t, u, **opts):
                return f"seal{u}"


def run(write):
    import csv
    from round514 import ROOT, BASE, publish, blc

    labels, totals = [], []
    with (ROOT / "round514" / "summary.csv").open() as f:
        baseline = {int(row["bits"]): row for row in csv.DictReader(f)}
    for n in range(38, 42):
        residual = []
        with (ROOT / "round514" / f"open{n}.csv").open() as f:
            rows = list(csv.DictReader(f))
        for row in rows:
            b = blc.parse(row["program"])
            values = [row[k] for k in BASE]
            if z := prove(b):
                labels.append([n, *values, z, prove(b, transfer=False) or ""])
            else:
                residual.append(values)
        start = int(baseline[n]["sources"])
        first = int(baseline[n]["union"])
        if start - first != len(rows):
            raise ValueError(f"intermediate count mismatch at {n} bits")
        new = len(rows) - len(residual)
        totals.append((n, start, first, new, first + new, len(residual)))
        print(n, len(rows), new, len(residual))
        publish(f"after520-{n}", BASE, residual, write)
    publish("frontier", ("bits", "sources", "first_five", "transfer_round",
                         "excluded", "remaining"), totals, write)
    publish("proofs520", ("bits", *BASE, "proof", "without_transfer"), labels, write)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    run(parser.parse_args().write)
