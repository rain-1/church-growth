"""An input-dependent hierarchy of transformers from AIT's wCubed. Note 162."""

import argparse

import blc
import diagonals
import feedback_ladder
from symbolic import D

# H h f y = y h f y
H = ((((((0, 2), 1), 0),),),)


def program(depth=0, seed=0):
    """λn. Q(n) H n C(n) n. Each tree uses only variable 0."""
    return (((((depth, H), 0), seed), 0),)


def tree(t):
    # Reuse the implication bit and hereditary powers from note 42.
    return diagonals.tree_clock((D, (((((t, 1), 0), 0),),)))


def clocks(t):
    """Return the two clocks even for a family member that fails at zero."""
    if type(t) != tuple or len(t) != 1:
        return None
    body = t[0]
    args = []
    for _ in range(4):
        if type(body) != tuple or len(body) != 2:
            return None
        body, arg = body
        args.append(arg)
    if args[0] != 0 or args[2] != 0 or args[3] != H:
        return None
    q, c = tree(body), tree(args[1])
    if q is not None and c is not None:
        return q, c


def strict(pair):
    q, c = pair
    return not q.accepts_zero or c.accepts_zero


def compare(left, right):
    """Eventual record sign for strict programs in either family."""
    a, b = clocks(left), clocks(right)
    if (a and not strict(a)) or (b and not strict(b)):
        return None
    if a and b:
        return a[0].compare(b[0]) or a[1].compare(b[1])
    if not a and not b:
        return feedback_ladder.compare(left, right)
    other = right if a else left
    if feedback_ladder.recognize(other):
        return 1 if a else -1
    return None


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("pair", nargs="*")
    args = p.parse_args()
    if not args.pair:
        for t in (
            feedback_ladder.program(2),
            program(),
            program(0, (0, 0)),
            program(((0, 0), 0)),
        ):
            bits = blc.encode(t)
            print(len(bits), bits)
    elif len(args.pair) == 2:
        print(
            {1: "left wins", 0: "eventual tie", -1: "right wins", None: "unsupported"}[
                compare(*map(blc.parse, args.pair))
            ]
        )
    else:
        p.error("supply two programs or omit both")
