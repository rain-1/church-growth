"""Exact depths for the two reset families and J. See Church Growth 479.

Each expression uses n = 6 floor(N/6). The three cells correspond to
N mod 6 in {0,1}, {2,3}, {4,5}. A tail result has no asserted onset.
"""
import argparse
from dataclasses import dataclass

import blc
import fixed34
import reset37
import reversal32
import towers
from symbolic import app, lam

B = blc.encode(fixed34.FIXED)
FIXED_STEP = fixed34.FIXED[0][0][1]
EXAMPLES = (reversal32.J, B, reset37.D, reset37.DELAY, reset37.OUTER,
            reset37.SEED, reset37.PROBE, reset37.SQUARE, reset37.CLOCK)


def field(i):
    """Human-readable hereditary base-n monomial or exponent."""
    if i == towers.N:
        return "n"
    terms = []
    for exponent, coefficient in towers.nodes[i]:
        if exponent == towers.ZERO:
            terms.append(str(coefficient))
            continue
        atom = "n" if exponent == towers.ONE else f"n^({field(exponent)})"
        terms.append(atom if coefficient == 1 else f"{coefficient}*{atom}")
    return " + ".join(terms) or "0"


@dataclass(frozen=True)
class Depth:
    scale: str
    clock: int
    shifts: tuple[int, int, int]
    onset: int | None = None

    def formulas(self):
        prefix = field(self.clock) + "/3"
        return tuple(prefix + (str(j) if j else "") for j in self.shifts)


def fixed(f):
    """B uses m as the last operand in the body of its update."""
    if not lam(f) or not app(f[0]):
        return None
    operator, term = f[0]
    seed = reset37.index(term)
    if seed is None:
        return None
    count = towers.ONE
    while app(operator):
        k = reset37.index(operator[0])
        if k is None:
            return None
        count = towers.mul(count, k)
        operator = operator[1]
    if operator == FIXED_STEP and count != towers.ONE:
        return reset37.Reset(count, seed)


def classify(bits):
    term = blc.parse(bits)
    if bits == reversal32.J:
        return Depth("Delta", towers.N, (-1,)*3, 6)
    reset = reset37.decode(term)
    if reset is not None:
        scale = "T"
    else:
        reset = fixed(term)
        if reset is None:
            return None
        scale = "L"
    if reset.mode == "delay":
        shifts = (-2, -2, 0)
    elif reset.mode == "probe":
        shifts = (-1, 0, 0)
    else:
        shifts = (-1 if reset.seed == towers.N else 0,) * 3
    return Depth(scale, reset.count, shifts, 6 if bits in (B, reset37.D) else None)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("programs", nargs="*")
    print("BLC   scale   range   |   cutoff pairs 01, 23, 45   (n = 6 floor(N/6))")
    for bits in cli.parse_args().programs or EXAMPLES:
        try:
            d = classify(bits)
        except ValueError as exc:
            cli.error(f"{bits} {exc}")
        if d is None:
            print(bits, "unknown")
        else:
            print(bits, d.scale, f"N >= {d.onset}" if d.onset else "eventually",
                  "|", *d.formulas(), sep="   ")
