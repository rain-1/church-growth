"""Generate and recognize the finite towers of omega in notes 173–175."""

import argparse
from dataclasses import dataclass

import blc
from diagonals import TreeClock
from symbolic import app, lam
from tromp_ladder import product_clock, tree


def operator(m):
    """L_m a_m ... a_1 y = y a_m ... a_1 y."""
    if type(m) is not int or m < 1:
        raise ValueError("the tower height must be a positive integer")
    t = 0
    for i in range(m, -1, -1):
        t = t, i
    for _ in range(m + 1):
        t = (t,)
    return t


def program(m, factors=(0,), seed=0):
    """Each factor and seed is an application tree over the variable 0."""
    t = operator(m)
    factors = tuple(factors)
    if not factors or any(tree(q) is None for q in (*factors, seed)):
        raise ValueError("expected at least one factor and valid numeral trees")
    for q in reversed(factors):
        t = q, t
    for _ in range(m - 1):
        t = t, 0
    return (((t, seed), 0),)


def winner(m):
    """A strict upper witness beating the matching diagonal at height m."""
    return program(m, ((0, 0),) if m % 2 else (0, 0))


@dataclass(frozen=True)
class Proof:
    height: int
    clock: TreeClock
    seed: TreeClock

    @property
    def bits(self):
        m = self.height
        return (m*m + 21*m + 20)//2 + 4*(self.clock.leaves + self.seed.leaves)

    @property
    def strict(self):
        return self.seed.accepts_zero or self.clock.accepts_zero == self.height % 2

    def compare(self, height, *, eventual=False):
        """Sign vs F[tau_height](n), or None without a comparison certificate."""
        if type(height) is not int or height < 1:
            raise ValueError("expected a positive tower height")
        if not (eventual or self.strict):
            return None
        if height != self.height:
            return 1 if height < self.height else -1
        if self.clock.leaves > 1 or height == 1:
            return 1
        return -1


def recognize(t):
    """Check syntax without relying on an enumeration or on reduction samples."""
    if not lam(t) or not app(t[0]) or t[0][1] != 0:
        return None
    t = t[0][0]
    if not app(t):
        return None
    t, seed = t
    c = tree(seed)
    if c is None:
        return None
    m = 1
    while app(t) and t[1] == 0:
        t = t[0]
        m += 1
    q = product_clock(t, operator(m))
    if q is not None:
        return Proof(m, q, c)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("terms", nargs="*", help="closed BLC programs")
    parser.add_argument("--height", type=int, help="generate one strict witness")
    parser.add_argument("--against", type=int, help="height of comparison tower")
    args = parser.parse_args()
    if args.terms and args.height is not None:
        parser.error("choose either programs or --height")
    if any(v is not None and v < 1 for v in (args.height, args.against)):
        parser.error("heights must be positive")
    examples = (args.height,) if args.height else range(1, 7)
    for bits in args.terms or [blc.encode(winner(m)) for m in examples]:
        try:
            proof = recognize(blc.parse(bits))
        except ValueError as exc:
            parser.error(f"invalid BLC ({exc})")
        print(len(bits), bits)
        if proof is None:
            print("  unsupported")
        elif not proof.strict:
            print("  excluded, returns I at zero")
        else:
            target = args.against or proof.height
            desc = {1: "above", -1: "below", None: "undecided against"}
            print(f"  strict, eventually {desc[proof.compare(target)]} F[tau_{target}](n)")


if __name__ == "__main__":
    main()
