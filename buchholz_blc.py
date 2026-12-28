"""Emit a closed BLC program majorizing a countable OT row. Report 354.

Examples:
    python3 buchholz_blc.py 2
    python3 buchholz_blc.py 11 --copies 3
"""
import argparse

import blc
import buchholz as b
import hydra_buchholz as h
from hydra_programs import operator


def program(a, copies=2):
    """Compile a countable OT (including zero) to a strict Church program."""
    if type(copies) is not int or copies < 2 or not b.ot(a) or (a and a[0][0] != 0):
        raise ValueError("need a countable OT and at least two copies")

    def ceiling(forest):
        return max((max(v, ceiling(cs)) for v, cs in forest), default=0)

    def build(tree):
        # Inside lambda n m h, the local h is index 0 and m is index 1.
        j, children = tree
        t = 1
        for _ in range(j):
            t = 0, t
        for child in children:
            t = build(child), t
        return t

    body = build(h.listing(h.encode(a), ceiling(a)))
    for _ in range(3):
        body = body, 1
    bind_h = (body,), operator(3, copies)
    # lambda f x. f (f (n f x)), in the scope of n.
    seed = (((1, (1, ((2, 1), 0))),),)
    return (((bind_h,), seed),)


def compile_blc(a, copies=2):
    return blc.encode(program(a, copies))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int, help="i in D_0 D_i 0 (positive)")
    parser.add_argument("--copies", type=int, default=2)
    args = parser.parse_args()
    print(compile_blc(b.diagonal(args.index), args.copies))
