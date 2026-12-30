"""Application grammar with a single repeated operand, report 527."""
from square526 import prove as check


def prove(b):
    if label := check(b, spines=True):
        return label.replace("clock", "slot")


def finite_failures(b):
    """Exact weak-head divergence inputs for the two-clock family of 527.

    A tuple is a complete answer. None means the source is outside the family.
    Both clocks are nested compositions of the supplied Church numeral.
    """
    from symbolic import D, K, app, lam

    if not (lam(b) and app(b[0]) and b[0][0] == D):
        return None
    t = b[0][1]
    k = 0
    while app(t) and t[0] == 0:
        k += 1
        t = t[1]
    if not (k and lam(t) and app(t[0]) and t[0][1] == 0):
        return None
    t = t[0][0]
    if not (app(t) and t[1] == K):
        return None
    t = t[0]
    s = 0
    while app(t) and t[0] == 1:
        s += 1
        t = t[1]
    if not s or t != 0:
        return None
    if s == 1:
        return tuple(2**h - 4 for h in range(3, 2*k + 4))
    return (2,) if s == 2 else ()


if __name__ == "__main__":
    import blc
    import csv
    from pathlib import Path

    for size in range(38, 42):
        with (Path(__file__).parent / "results/round514" / f"after520-{size}.csv").open() as f:
            for row in csv.DictReader(f):
                failures = finite_failures(blc.parse(row["program"]))
                if failures is not None:
                    print(size, row["rank"], failures)
