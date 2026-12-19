"""Compare coupled rows and tree clocks, including their equal-clock case."""

from dataclasses import dataclass

import diagonals
from arithmetic import D, M, diagonal, it
from growth37 import compare_feedback
from symbolic import app, lam

STEP = ((1, ((1, (0, 1)),)),)


def coupled(q):
    """λn.Q(n) (λx.n (λb.x (b x))) n n."""
    return ((it(STEP, M, q), M),)


def tree(q):
    return D, diagonal((((q, 1), 0), 0))


@dataclass(frozen=True)
class Law:
    clock: diagonals.TreeClock
    coupled: bool


def extract(f):
    if lam(f) and app(f[0]) and app(f[0][0]) and app(f[0][0][0]):
        q = f[0][0][0][0]
        if f == coupled(q) and (c := diagonals.tree_clock(tree(q))):
            return Law(c, True)
    if c := diagonals.tree_clock(f):
        return Law(c, False)


def compare(f, g):
    """Sign of eventual running-record difference, including strict feedback programs."""
    a, b = extract(f), extract(g)
    if (a and not a.clock.accepts_zero) or (b and not b.clock.accepts_zero):
        return None
    if not a and not b:
        return compare_feedback(f, g)
    # Every accepted feedback program beats any primitive recursive level count.
    if not a:
        return 1 if compare_feedback(f, f) == 0 else None
    if not b:
        return -1 if compare_feedback(g, g) == 0 else None
    return a.clock.compare(b.clock) or int(a.coupled) - int(b.coupled)


if __name__ == "__main__":
    import sys

    import blc

    if len(sys.argv) != 3:
        raise SystemExit("usage: python3 coupled40.py LEFT_BITS RIGHT_BITS")
    sign = compare(*(blc.parse(b) for b in sys.argv[1:]))
    print(
        {None: "outside the strict families", 0: "eventual tie", 1: "left wins", -1: "right wins"}[
            sign
        ]
    )
