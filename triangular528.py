"""Read the application triangle of two recursive operator families. Note 528."""
import csv

import blc
from negative42 import free
from screen37 import beta
from symbolic import D, I, K, app, lam, replace, small

PAIR = ((((0, 1), 0),),)
CHAIN = (((0, (1, 0)),),)


def numeric(t):
    return t == 0 or app(t) and numeric(t[0]) and numeric(t[1])


def family(t):
    # Work in the one-variable context m. Save the exact index expression.
    if not app(t) or not lam(t[1]) or 0 in free(t[1][0]):
        return None
    if not numeric(replace(t[1][0], I)):
        return None
    a, count = t[0], []
    while app(a) and numeric(a[0]):
        count.append(a[0])
        a = a[1]
    if count and a in (CHAIN, PAIR):
        return a, tuple(count)


def judge(t):
    if not app(t):
        return None
    u, v = t
    if u == D:
        u = v
    left = family(u)
    if not left:
        return None
    form, i = left
    if numeric(v) or v == I:
        return "numeral"
    if v == D:
        return "numeral" if form == CHAIN else "square-power"
    if v == K and form == PAIR:
        return "predecessor"
    right = family(v)
    if right:
        if form == CHAIN:
            return "numeral"
        if right[0] == PAIR:
            return "numeral" if i == right[1] else "triangle"


def prove(t):
    if free(t):
        raise ValueError("closed sources only")
    for step in range(9):
        if lam(t) and (answer := judge(t[0])):
            return f"{answer}-{step}"
        v = beta(t)
        if v == t or not small(v, 120):
            break
        t = v


def run(write):
    from round521 import BASE, ROOT, publish
    labels, totals = [], []
    with (ROOT / "round521" / "summary.csv").open() as f:
        baseline = {int(row["bits"]): row for row in csv.DictReader(f)}
    for n in range(38, 42):
        residual = []
        with (ROOT / "round521" / f"open{n}.csv").open() as f:
            rows = list(csv.DictReader(f))
        for row in rows:
            values = [row[k] for k in BASE]
            if z := prove(blc.parse(row["program"])):
                labels.append([n, *values, z])
            else:
                residual.append(values)
        start = int(baseline[n]["sources"])
        first = int(baseline[n]["union"])
        if start - first != len(rows):
            raise ValueError(f"intermediate count mismatch at {n} bits")
        new = len(rows) - len(residual)
        totals.append((n, start, first, new, first + new, len(residual)))
        print(*totals[-1])
        publish(f"after528-{n}", BASE, residual, write)
    publish("frontier", ("bits", "sources", "first_six", "triangle", "excluded",
                         "remaining"), totals, write)
    publish("proofs528", ("bits", *BASE, "proof"), labels, write)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    run(parser.parse_args().write)
