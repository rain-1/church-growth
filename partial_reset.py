"""Partial numerical profiles of the reset family, report 278.

Check open beta identities and the affine budgets in the hand proof.
The hierarchy comparison and the proof of head divergence are by induction
in reports 278 and 139. No large numeral is constructed here.
"""

from itertools import product

import blc
from balance41 import same
from packets41 import decide, packet
from tier35 import reduce_pass


BITS = "000101100001100000010110110111010"
LONG = "00010101011000011000000101101101110101010"
STEP = (packet(0, 1, 2),)


def source(probes):
    """The program with 0, 1, or 2 trailing copies of the input."""
    if probes not in (0, 1, 2):
        raise ValueError("use zero, one or two probes")
    term = ((0, STEP), 0)
    for _ in range(probes):
        term = (term, 0)
    return (term,)


def profile(term, n):
    """Apply the proved domain theorem only to its three exact sources."""
    if n < 0:
        raise ValueError("negative input")
    for probes in range(3):
        if term == source(probes):
            break
    else:
        return None
    if n >= 3 and n % 2:
        return "head-divergent"
    if n < 2:
        numerical = (n == 0 and probes == 0) or probes == 2
    else:
        numerical = n % 3 in ((0,), (0, 2), (0, 1, 2))[probes]
    return "numeral" if numerical else "other-normal-form"


def require(truth, explanation):
    if not truth:
        raise ValueError(explanation)


def identities():
    # Open variables represent arbitrary terms. The two binders of T_x
    # move every captured index by two positions.
    def t(x):
        return ((((0, 1), x + 2),),)

    x, m, a, b, u, v = range(6)
    require(same((STEP, x), (x, t(x))), "update")
    require(same(((t(x), a), b), ((b, a), x)), "argument order")
    A, B = t(m), t(u)
    equations = {
        "descending adjacent pair": (
            ((A, v), (A, (A, v))), (((v, (A, v)), m), m)
        ),
        "third update": (((A, v), t(x)), ((m, v), x)),
        "bottom pair": (((B, (A, B)), m), ((m, (A, B)), u)),
        "D row": (((B, v), x), ((x, v), u)),
        "H row": (((A, v), x), ((x, v), m)),
        "F1 U": (((A, B), u), ((u, B), m)),
        "F1 D": (((A, B), (B, v)), (((u, v), u), m)),
        "power shift": (((A, v), u), ((u, v), m)),
    }
    for name, (left, right) in equations.items():
        require(same(left, right), name)


def budgets():
    # Each expression is multi-affine in the displayed variables.
    # All coefficients after translating the origin to the stated minimum
    # must be nonnegative. They are the mixed first differences there.
    def nonnegative(f, *minimum):
        for mask in product((0, 1), repeat=len(minimum)):
            coefficient = 0
            for delta in product(*(range(k + 1) for k in mask)):
                args = [a + b for a, b in zip(minimum, delta)]
                coefficient += (-1)**(sum(mask) - sum(delta)) * f(*args)
            require(coefficient >= 0, (minimum, mask, coefficient))

    nonnegative(lambda s, x, t: s + 2*t*x - x - 2*(t+1), 6, 6, 1)
    nonnegative(lambda s, r: s + 2*(r+s-1) - r - 2, 6, 6)
    nonnegative(lambda s, x: (s+2*x)+s-1 - (2*x+2), 6, 6)
    nonnegative(lambda s, x: s + (x-2) - x, 6, 6)
    nonnegative(lambda s, x: s + (x-4) - x, 6, 6)
    nonnegative(lambda s: 8*s - (2*(s+5)+3), 6)


def check():
    require(blc.parse(BITS) == source(0), "33-bit source")
    require(blc.parse(LONG) == source(2), "41-bit source")
    require(profile((0,), 7) is None, "outside family")
    zero, one = ((0,),), (((1, 0),),)
    for probes in range(3):
        term = source(probes)
        require(decide(term)[:3] == ("no", "packet-odd", 3), "odd witness")
        for n, arg in enumerate((zero, one)):
            t = (term, arg)
            for _ in range(20):
                t = reduce_pass(t)
            # At 0, the answers are zero, I, zero. At 1, the first two
            # answers are T_M and T_M M, respectively.
            expected = (
                (zero, (0,), zero),
                (((((0, 1), one),),), (((0, one), one),), one),
            )[n][probes]
            require(t == expected, ("boundary", probes, n, t, expected))
        tags = {"numeral": "N", "other-normal-form": "X", "head-divergent": "D"}
        print(blc.encode(term), "".join(tags[profile(term, n)] for n in range(19)))
    identities()
    budgets()


if __name__ == "__main__":
    check()
