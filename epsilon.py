"""Church programs with variable tower height. Notes 182–185.

The public operations build ordinary untyped lambda terms and recognize
the hypotheses of hand-proved comparisons. No giant value is evaluated.
"""
import argparse
from dataclasses import dataclass

import ait_import
import blc
from diagonals import TreeClock
from symbolic import D, I, app, lam
from tromp_ladder import product_clock, tree


def term(text):
    return ait_import.compile_term(ait_import.parse(text))


ZERO = term(r"\x\y.y")
SUCCESSOR = term(r"\m\f\x.f (m f x)")
START = term(r"\s\y.s y y")
NEXT = term(r"\s\x\y.s y x y")
FINISH = term(r"\d.d (\x.x)")
TROMP = term(r"\c\d.c (\s\x.d (\h.s h x)) (d (\x.x))")
COPY = term(r"\c\d.c (\s\x.d (\h.s h x)) (d d)")

# A template gives the operation, terminal continuation and remaining arguments.
# Variable zero refers to the outer Church input at each of these sites.
FAMILIES = {
    "exact": (TROMP, FINISH, NEXT, SUCCESSOR, 0),
    "original": (TROMP, ZERO, START, 0),
    "copy": (COPY, ZERO, START, 0),
    "retain": (COPY, D, START, 0),
}


def program(family="exact", factors=(0,)):
    """Each factor is a binary application tree with 0 for each input leaf."""
    factors = tuple(factors)
    if not factors or any(tree(q) is None for q in factors):
        raise ValueError("the clock requires nonempty numeral trees")
    t, *args = FAMILIES[family]
    for q in reversed(factors):
        t = q, t
    for a in args:
        t = t, a
    return (t,)


def force(f):
    """For closed f, λn.f n I n. Contract the initial redex if f is a lambda."""
    body = f[0] if lam(f) else (f, 0)
    return (((body, I), 0),)


@dataclass(frozen=True)
class Proof:
    family: str
    clock: TreeClock
    forced: bool = False

    @property
    def strict(self):
        # If every factor returns I at zero, the bracket returns G.
        # For Tromp's original this supplies Z Z = I at the bottom.
        return self.family != "original" or not self.clock.accepts_zero

    @property
    def sign(self):
        """Eventual output-index comparison with F_{epsilon_0}(n), or None."""
        if not self.strict:
            return None
        if self.forced:
            return -1
        if self.clock.leaves > 1:
            return 1
        return 0 if self.family == "exact" else -1

    def describe(self):
        if not self.strict:
            return "excluded, returns I at zero"
        if self.forced:
            return "strict identity, weak-head cost at least the inner index"
        if self.sign == 0:
            return "strict, exact epsilon_0 diagonal on every input"
        return "strict, eventually " + ("above" if self.sign > 0 else "below") + " the diagonal"


def recognize(t):
    """Syntactic recognition only. Unsupported terms have no verdict."""
    if not lam(t):
        return None
    body = t[0]
    forced = app(body) and body[1] == 0 and app(body[0]) and body[0][1] == I
    if forced:
        body = body[0][0]
    for name, (step, *args) in FAMILIES.items():
        u = body
        for arg in reversed(args):
            if not app(u) or u[1] != arg:
                break
            u = u[0]
        else:
            q = product_clock(u, step)
            if q is not None:
                # The cost readout theorem assumes literal numerals, even at zero.
                if forced and not Proof(name, q).strict:
                    return None
                return Proof(name, q, forced)


def examples():
    yield program("copy")
    yield program("original")
    yield program("retain")
    yield program("copy", (0, 0))
    yield program("copy", ((0, 0),))
    yield force(program("copy"))
    yield program()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("terms", nargs="*", help="closed BLC programs")
    args = parser.parse_args()
    for bits in args.terms or [blc.encode(t) for t in examples()]:
        try:
            proof = recognize(blc.parse(bits))
        except ValueError as exc:
            parser.error(f"invalid BLC ({exc})")
        print(len(bits), bits)
        if proof is None:
            print("  unsupported")
        else:
            print(" ", proof.family, proof.describe())


if __name__ == "__main__":
    main()
