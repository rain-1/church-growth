"""Compare literal Church outputs with fast-growing functions. Notes 167, 216 and 312–313."""

import argparse
from dataclasses import dataclass

import blc
import diagonals
import feedback_ladder
import omega47
import swapped_growth
import tromp_ladder


@dataclass(frozen=True)
class Bound:
    """A two-call bound, or a one-input shift for the transformer diagonal."""

    family: str
    strict: bool
    level: str  # omega, or omega^omega
    offset: int  # finite addition at omega, or -1 for the shifted diagonal

    def compare(self, coefficients, *, eventual=False):
        """Eventual sign against F_alpha. None if strictness is required but fails.

        Low to high coefficients of alpha in Cantor normal form, e.g.
        (1, 2, 3) for omega^2*3 + omega*2 + 1. Use 'diag' for omega^omega.
        """
        if not (self.strict or eventual):
            return None
        if coefficients == "diag":
            return 1 if self.level == "omega^omega" and self.offset == 0 else -1
        c = tuple(coefficients)
        if not c or any(type(a) != int or a < 0 for a in c):
            raise ValueError("expected nonnegative integer coefficients")
        if self.level == "omega^omega":
            return 1  # Even the shifted diagonal beats every fixed polynomial.
        if any(c[2:]):
            return -1
        omega = c[1] if len(c) > 1 else 0
        return 1 if (omega, c[0]) <= (1, self.offset) else -1

    def interval(self):
        if self.offset == -1:
            return "F[omega^omega](n-1) < index < F[omega^omega](n)"
        symbol = self.level + (f"+{self.offset}" if self.offset else "")
        f = f"F[{symbol}]"
        measure = "record index" if self.family == "swapped" else "index"
        return f"{f}(n) < {measure} < {f}({f}(n))"


def recognize(term):
    """Match inductive growth theorems. Input is a parsed closed BLC term."""
    clocks = tromp_ladder.clocks(term)
    if clocks:
        return Bound("transformer", tromp_ladder.strict(clocks),
                     "omega^omega", -1 if clocks[0].leaves == 1 else 0)
    copy = omega47.recognize(term)
    if copy:
        return Bound("self-copy", copy.strict, "omega^omega", -1 if copy.clock.leaves == 1 else 0)
    feedback = feedback_ladder.recognize(term)
    if feedback:
        return Bound("feedback", True, "omega", feedback[0])
    clock = diagonals.tree_clock(term)
    if clock:
        return Bound("tree", clock.accepts_zero, "omega", 0)
    if swapped_growth.recognize(term):
        return Bound("swapped", True, "omega", 1)
    return None


def examples():
    yield blc.parse("010001101000000101010110101101010")
    yield feedback_ladder.program(1)
    yield tromp_ladder.program()
    yield tromp_ladder.program((0, 0))
    yield tromp_ladder.program((0, 0), (0, 0))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", nargs="*", help="closed BLC, default five examples")
    parser.add_argument("--against", default="diag",
                        help="low-to-high coefficients, e.g. 1,1 for omega+1, or diag")
    parser.add_argument("--eventual", action="store_true", help="allow I at zero")
    args = parser.parse_args()
    alpha = args.against
    if alpha != "diag":
        try:
            alpha = tuple(int(a) for a in alpha.split(","))
            if min(alpha) < 0:
                raise ValueError
        except ValueError:
            parser.error("use diag or comma-separated nonnegative integers")
    for term in map(blc.parse, args.programs) if args.programs else examples():
        bits = blc.encode(term)
        print(len(bits), bits)
        bound = recognize(term)
        if bound is None:
            print("  unsupported")
            continue
        print(" ", bound.family, "strict" if bound.strict else "I at zero")
        sign = bound.compare(alpha, eventual=args.eventual)
        if sign is None:
            print("  excluded from strict comparisons")
        else:
            print(" ", bound.interval(), " / ", "above" if sign > 0 else "below",
                  "target", args.against)


if __name__ == "__main__":
    main()
