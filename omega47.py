"""A two-sided growth test for self-copying towers. Notes 308 and 309.

Clocks are symbolic. The finite audit executes ordinal inequalities, never
the enormous Church outputs. CNFs are decreasing tuples of exponents with
repetition, ordered by ordinary Python tuple comparison.
"""
import argparse
from dataclasses import dataclass
from functools import cache

import blc
from diagonals import TreeClock
import epsilon
import polymorphic
from symbolic import app, lam
from tromp_ladder import product_clock

ZERO = ()
ONE = (ZERO,)


def add(a, b):
    """Ordinal addition, including absorption of a smaller final power."""
    return tuple(e for e in a if not b or e >= b[0]) + b


def tower(k, a=ONE):
    if k < 0:
        raise ValueError("negative tower height")
    for _ in range(k):
        a = (a,)
    return a


@cache
def atom(i):
    if i < 0:
        raise ValueError("negative atom")
    return (ZERO, ONE)[i] if i <= 1 else tower(1, add(atom(i-1), ONE))


def word(letters):
    """Right-associated word. Zero stands for any numerical letter."""
    *prefix, last = letters
    degree = atom(last)
    for i in reversed(prefix):
        degree = add(degree, tower(1, atom(i)))
    return degree


def action(r, beta, d, gamma=ZERO):
    """Return the new degree and the ordinal charged to the application."""
    if not 0 <= d < r or (d == 0 and gamma):
        raise ValueError("invalid test ranks or base degree")
    degree = add(gamma, tower(r-d, beta))
    return (degree if d else ZERO), tower(d, degree)


def price(base, theta):
    """Index of K_theta. Left multiplication by omega acts on each power."""
    return add(base, tuple(add(ONE, e) for e in theta)) + ONE * 5


def ceiling(a, b):
    if not (a >= 0 and b in (a, a-1) and b >= 0):
        raise ValueError("stage outside the triangle")
    return tower(b+2, add(atom(a+1), ONE))


def stages(height):
    """The input to each new stage is the previous projection theorem."""
    if height < 1:
        raise ValueError("positive height required")
    base = ceiling(0, 0)
    for a in range(1, height+1):
        for b in (a-1, a):
            bound = ceiling(a, b)
            yield a, b, base, bound
            base = bound


def audit(height):
    """Check all stage ceilings, including the last single-atom projection."""
    for a, b, base, bound in stages(height):
        cap = tower(b+2, atom(a+1))
        if not price(base, cap) + ONE * 2 < bound:
            raise ArithmeticError(("stage", a, b))
        if (a, b) == (height, height-1):
            # X_height acts on X_0 at rank one, then on its raw numeral.
            out, cost = action(b+2, atom(a), 1, atom(0))
            if action(1, out, 0)[1] != cost:
                raise ArithmeticError("inconsistent readout")
            if not cost < base or not price(base, base) + ONE * 2 < tower(2*a+1):
                raise ArithmeticError(("final projection", a))
    return 2*height


def show(expr):
    if expr == "n":
        return expr
    op, a, b = expr
    return f"({show(a)}{op}{show(b)})"


@dataclass(frozen=True)
class Bounds:
    clock: TreeClock

    def below_epsilon_program(self, other):
        """Sufficient eventual comparison of records, returning None on a miss."""
        p = epsilon.recognize(other)
        if p and not p.forced and p.strict and p.clock.compare(self.clock) > 0:
            return True
        return None

    def describe(self):
        return (f"strict, k = {show(self.clock.index)}, n >= 16\n"
                "  F[omega^(k-1) + (n-1)](n^n) < index < F[tau(2k+1)](n)")


def recognize(t):
    """Recognize lambda m. (Q1 (... (Qj H))) m m m with numeral-tree factors."""
    if not lam(t):
        return None
    body = t[0]
    for _ in range(3):
        if not app(body) or body[1] != 0:
            return None
        body = body[0]
    q = product_clock(body, polymorphic.H)
    if q is None:
        return None
    return Bounds(q)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", type=int, default=12, metavar="HEIGHT")
    parser.add_argument("terms", nargs="*", help="closed BLC programs")
    args = parser.parse_args()
    if args.audit:
        print("Checked projection stages:", audit(args.audit))
    examples = (polymorphic.program(fs) for fs in ((0,), (0, 0), ((0, 0),)))
    for bits in args.terms or list(map(blc.encode, examples)):
        p = recognize(blc.parse(bits))
        print(len(bits), bits)
        if not p:
            print("  unsupported")
            continue
        print(" ", p.describe())
        for fs in ((0,), (0, 0), ((0, 0),)):
            rival = epsilon.program("copy", fs)
            if p.below_epsilon_program(rival):
                print("  eventually beaten by", blc.encode(rival))
                break


if __name__ == "__main__":
    main()
