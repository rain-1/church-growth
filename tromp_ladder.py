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
    return product_program((depth,), seed)


def product_program(factors, seed=0):
    """λn. Q1(n) (... (Qk(n) H)) n C(n) n with at least one factor."""
    factors = tuple(factors)
    if not factors:
        raise ValueError("the clock needs at least one factor")
    op = H
    for q in reversed(factors):
        op = q, op
    return ((((op, 0), seed), 0),)


def tree(t):
    # Reuse the implication bit and hereditary powers from note 42.
    return diagonals.tree_clock((D, (((((t, 1), 0), 0),),)))


def clocks(t):
    """Return the two clocks even for a family member that fails at zero."""
    if type(t) != tuple or len(t) != 1:
        return None
    body = t[0]
    args = []
    for _ in range(3):
        if type(body) != tuple or len(body) != 2:
            return None
        body, arg = body
        args.append(arg)
    if args[0] != 0 or args[2] != 0:
        return None
    c = tree(args[1])
    if c is None:
        return None
    q = product_clock(body, H)
    if q is not None:
        return q, c


def product_clock(body, operator):
    """Recognize Q1 (... (Qk operator)), returning the clock or None."""
    q = None
    while body != operator:
        if type(body) != tuple or len(body) != 2:
            return None
        factor, body = body
        a = tree(factor)
        if a is None:
            return None
        # A numeral iterating a power multiplies its length. At zero
        # exactly the conjunction of the implication bits preserves the operator.
        q = a if q is None else diagonals.TreeClock(
            q.leaves + a.leaves, q.accepts_zero and a.accepts_zero,
            ("*", q.index, a.index),
        )
    return q


def one_h(t):
    """Note 173. Compare the positive tail only, with no claim about zero."""
    if type(t) != tuple or len(t) != 1:
        return None

    def path(u):
        if u == H:
            return []
        if type(u) != tuple or len(u) != 2:
            return None
        for direction, child, sibling in (("R", *u), ("L", *u[::-1])):
            q = tree(sibling)
            if q is not None:
                prefix = path(child)
                if prefix is not None:
                    return prefix + [(direction, q.leaves)]

    steps = path(t[0])
    if steps is None:
        return None
    r = 0
    runs = [0, 0, 0]
    for direction, leaves in steps:
        if direction == "R":
            r += 1
            if r == 3:
                a, b, _ = runs
                return "above" if a >= 2 or (a == 1 and b) else "below"
        else:
            runs[r] += leaves
    return "non-numerical"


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
