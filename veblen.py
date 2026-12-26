"""Strict Church programs with variable fixed-point rows (notes 217–219).

Only the small inputs are evaluated. The output on the infinite tail is
bounded by the structural theorems, never estimated from samples.
"""

import argparse
import csv
from dataclasses import dataclass
import sys

import blc
from ait_replay import output
from diagonals import TreeClock
from epsilon import COPY, FINISH, START, TROMP, term
from symbolic import D, app, lam
from tromp_ladder import product_clock, tree


# q ranges over nonempty products of input application trees.
# In each template q iterates 'step' before the remaining arguments.
SLOW = term(r"\a\k\d.d (\h.h (d (\y.y a k d)))")
TOKEN = term(r"\s\a\k\d.d (\h.h (d (\y.s (y y) a k d)))")
NEST = ((((0, TOKEN), TROMP), FINISH),)
RAISE = (((((0, TOKEN), 1), FINISH),),)
TEMPLATES = {
    "flat": (SLOW, COPY, D, START, 0),
    # g is shared by a let outside λn in the stack program.
    "stack": (1, FINISH, TOKEN, 1, D, START, 0),
    "nest": (NEST, FINISH, START, 0),
    "row": (RAISE, TROMP, FINISH, START, 0),
}


def program(family="row", factors=(0,)):
    """Compile a closed de Bruijn term. A leaf in a clock is variable zero."""
    factors = tuple(factors)
    if not factors or any(tree(t) is None for t in factors):
        raise ValueError("expected a nonempty product of input trees")
    op, *args = TEMPLATES[family]
    for q in reversed(factors):
        op = q, op
    for arg in args:
        op = op, arg
    body = (op,)
    return ((body,), TROMP) if family == "stack" else body


@dataclass(frozen=True)
class Proof:
    family: str
    clock: TreeClock
    zero: int | str

    @property
    def strict(self):
        return self.zero != "I"

    @property
    def bound(self):
        """A strict lower bound at the same n, with the first covered input."""
        if self.family == "flat":
            return ("epsilon_(omega^omega)", 2) if self.clock.leaves > 1 else ("epsilon_0", 3)
        if self.family == "nest" and self.clock.leaves == 1:
            return "epsilon_0", 2
        return {"stack": "epsilon_(epsilon_0)", "nest": "zeta_0", "row": "phi_omega(0)"}[self.family], 2


def recognize(t):
    """Match the whole template, including binders, and validate both boundaries."""
    for name, (step, *args) in TEMPLATES.items():
        u = t
        if name == "stack":
            if not (app(u) and u[1] == TROMP and lam(u[0])):
                continue
            u = u[0][0]
        if not lam(u):
            continue
        u = u[0]
        for arg in reversed(args):
            if not (app(u) and u[1] == arg):
                break
            u = u[0]
        else:
            q = product_clock(u, step)
            if q is None:
                continue
            try:
                zero = output(t, 0, limit=50000)
                one = output(t, 1, limit=50000)
            except (TimeoutError, ValueError):
                return None
            if zero in (0, "I") and one == 1:
                return Proof(name, q, zero)


def trees(m):
    if m == 1:
        yield 0
    for i in range(1, m):
        for a in trees(i):
            for b in trees(m - i):
                yield a, b


def clocks(m):
    """All ordered products with exactly m input leaves."""
    if m == 0:
        yield ()
    for i in range(1, m + 1):
        for a in trees(i):
            for rest in clocks(m - i):
                yield (a, *rest)


def search(leaves):
    for name in TEMPLATES:
        for size in range(1, leaves + 1):
            for factors in clocks(size):
                t = program(name, factors)
                bits = blc.encode(t)
                proof = recognize(blc.parse(bits))
                if proof is None or proof.family != name or proof.clock.leaves != size:
                    raise ValueError(f"unverified template {bits}")
                yield bits, proof


def write_csv(stream, leaves):
    w = csv.writer(stream, lineterminator="\n")
    w.writerow(("family", "leaves", "clock", "bits", "zero", "one", "strict", "above_row", "from_n", "blc"))
    for bits, p in search(leaves):
        w.writerow((p.family, p.clock.leaves, p.clock.index, len(bits), p.zero, 1,
                    int(p.strict), *p.bound, bits))


def examples():
    for name in TEMPLATES:
        factors = ((0, 0),) if name in ("flat", "nest") else (0,)
        yield blc.encode(program(name, factors))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", type=int, metavar="LEAVES", help="enumerate clocks up to LEAVES")
    parser.add_argument("terms", nargs="*", help="closed BLC programs")
    args = parser.parse_args()
    if args.csv is not None:
        if args.terms or args.csv < 1:
            parser.error("--csv expects a positive leaf limit and no terms")
        write_csv(sys.stdout, args.csv)
        return
    for bits in args.terms or examples():
        try:
            proof = recognize(blc.parse(bits))
        except ValueError as exc:
            parser.error(f"invalid BLC ({exc})")
        print(len(bits), bits)
        if proof is None:
            print("  unsupported")
        else:
            row, start = proof.bound
            print(" ", proof.family, "strict" if proof.strict else "I at zero",
                  f"| output index > F_{{{row}}}(n) for n >= {start}")


if __name__ == "__main__":
    main()
