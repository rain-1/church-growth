"""Self-copying towers. Notes 311–314 sharpen the bounds of notes 308 and 309.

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
import tromp_ladder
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
    copies: int = 2

    @property
    def strict(self):
        return not self.clock.accepts_zero or self.copies % 2 == 0

    def compare_doubled_row(self, n, x):
        """Sign of the index at n versus F[omega^(clock(n)-1) * 2](x).

        Fix the ordinal at program input n even when x differs. Note 314.
        The cut applies to the positive tail without testing input zero.
        """
        if self.copies != 2 or type(n) is not int or type(x) is not int or n < 16 or x < 2:
            return None
        return 1 if x < 2*n else -1

    def below_epsilon_program(self, other):
        """Sufficient eventual comparison of records, returning None on a miss."""
        p = epsilon.recognize(other)
        if self.strict and p and not p.forced and p.strict:
            return True
        return None

    def describe(self):
        side = "below" if self.clock.leaves == 1 else "above"
        domain = "strict" if self.strict else "I at zero"
        if self.copies == 2:
            interval = "G(x) = F[omega^(k-1) * 2](x), G(2n-1) < index < G(2n)"
        else:
            t = self.copies-2
            interval = (f"H(x) = F[omega^(k-1) * 3](x), "
                        f"H^[{t}](n) < index < H^[{t}](3n+1)")
        return (f"{domain}, {self.copies} copies, k = {show(self.clock.index)}, "
                f"n >= {max(16, self.copies)}\n"
                f"  {interval}\n"
                f"  eventually {side} F[omega^omega](n)")


def program(copies=2, factors=(0,)):
    """lambda m. Q1 (...(Qk H_c)) m m m with H_c g a y = y g ... g a y."""
    if type(copies) is not int or copies < 2:
        raise ValueError("at least two copies required")
    body = 0
    for _ in range(copies):
        body = body, 2
    op = ((body, 1), 0)
    for _ in range(3):
        op = (op,)
    clock = op
    for q in reversed(tuple(factors)):
        clock = q, clock
    if product_clock(clock, op) is None:
        raise ValueError("nonempty list of numeral trees required")
    return ((((clock, 0), 0), 0),)


def recognize(t):
    """Recognize lambda m. (Q1 (... (Qj H))) m m m with numeral-tree factors."""
    if not lam(t):
        return None
    body = t[0]
    for _ in range(3):
        if not app(body) or body[1] != 0:
            return None
        body = body[0]
    op = body
    while app(op):
        op = op[1]
    core = op
    for _ in range(3):
        if not lam(core):
            return None
        core = core[0]
    for arg in (0, 1):
        if not app(core) or core[1] != arg:
            return None
        core = core[0]
    copies = 0
    while app(core) and core[1] == 2:
        copies += 1
        core = core[0]
    if core != 0 or copies < 2:
        return None
    q = product_clock(body, op)
    return Bounds(q, copies) if q else None


def compare(left, right):
    """Eventual running-record sign for strict programs in the two ladders.

    At equal clock more copies of g win, then the single-g tree seed.
    A strict unforced epsilon stack wins against either ladder. At least
    one operand must be a ladder. Return None outside the supported cases.
    """
    def entry(term):
        bound = recognize(term)
        if bound and bound.strict:
            return bound.clock, bound.copies, None
        pair = tromp_ladder.clocks(term)
        if pair and tromp_ladder.strict(pair):
            return pair[0], 1, pair[1]
        return None

    a, b = entry(left), entry(right)
    if a and b:
        order = a[0].compare(b[0])
        if order:
            return order
        if a[1] != b[1]:
            return 1 if a[1] > b[1] else -1
        return 0 if a[1] > 1 else a[2].compare(b[2])
    if a or b:
        stack = epsilon.recognize(right if a else left)
        if stack and stack.strict and not stack.forced:
            return -1 if a else 1
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", type=int, default=12, metavar="HEIGHT")
    parser.add_argument("--compare", nargs=2, metavar=("LEFT", "RIGHT"),
                        help="compare two BLC programs by eventual running maximum")
    parser.add_argument("terms", nargs="*", help="closed BLC programs")
    args = parser.parse_args()
    if args.compare:
        sign = compare(*map(blc.parse, args.compare))
        print({1: "left wins", -1: "right wins", 0: "eventual tie", None: "unknown"}[sign])
        return
    if args.audit:
        print("Checked projection stages (note 309):", audit(args.audit))
    examples = (program(2), program(3), program(4), program(2, (0, 0)))
    for bits in args.terms or list(map(blc.encode, examples)):
        p = recognize(blc.parse(bits))
        print(len(bits), bits)
        if not p:
            print("  unsupported")
            continue
        print(" ", p.describe())
        if p.strict:
            print("  eventually beaten by the 77-bit stack", blc.encode(epsilon.program("copy")))


if __name__ == "__main__":
    main()
