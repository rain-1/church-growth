"""Sufficient tests for the 47-bit hierarchy in notes 186 and 187."""
from dataclasses import dataclass

import blc
from epsilon import term
from ait_replay import output
from symbolic import lam, app
from tromp_ladder import product_clock

H = term(r"\g\a\y.y g g a y")


def program(factors=(0,)):
    """Generate an input-dependent height. The default has height n."""
    op = H
    for q in reversed(factors):
        op = q, op
    return ((((op, 0), 0), 0),)


def height(t):
    """Lower bound on the height of X as slope*n+offset, capped at 2*n+1."""
    slope = offset = 0
    while t != 0:
        if not app(t):
            return None
        op, t = t
        if op == H:
            offset = 1
        else:
            q = product_clock(op, H)
            if q is None:
                return None
            slope = min(2, slope + q.leaves)
    return slope, offset


def member(t):
    return height(t) is not None or (app(t) and all(map(member, t)))


@dataclass(frozen=True)
class Proof:
    height_floor: tuple | None

    @property
    def beats_fixed_rows(self):
        return self.height_floor is not None and self.height_floor[0] >= 1

    @property
    def beats_matching_j(self):
        return self.beats_fixed_rows and sum(self.height_floor) >= 2


def recognize(t, *, limit=10000):
    """None means unknown. A returned proof certifies strict output."""
    if not (lam(t) and app(t[0]) and t[0][1] == 0):
        return None
    a = t[0][0]
    if not (app(a) and a[1] == 0 and member(a[0])):
        return None
    try:
        if any(output(t, n, limit=limit) == "I" for n in (0, 1)):
            return None
    except (TimeoutError, ValueError, RecursionError):
        return None
    return Proof(height(a[0]))


if __name__ == "__main__":
    for f in [program(), program((0, 0))]:
        bits = blc.encode(f)
        proof = recognize(blc.parse(bits))
        print(len(bits), bits, proof)
        if proof and proof.beats_fixed_rows:
            print("  strict, above every fixed row below omega^omega")
        if proof and proof.beats_matching_j:
            print("  also above F[omega^omega](n)")
