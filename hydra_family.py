"""Bounds for the canonical linear programs P_{d,c}. See reports 362–364.

python3 hydra_family.py --bits 200 > results/hydra-family.csv
Blank bounds are unknown to this table. It only records comparisons with
the specified Buchholz diagonal. All claims concern positive inputs.
"""
import argparse
import csv
from math import gcd
import sys

import blc
from hydra_programs import program, recognize


def bits(d, c):
    if type(d) is not int or type(c) is not int or d < 2 or c < 1:
        raise ValueError("need d >= 2 and c >= 1")
    return (d*d + 19*d + 28)//2 + (d+4)*c


def profile(d, c):
    size = bits(d, c)
    source = program(d, c)
    text = blc.encode(source)
    proof = recognize(blc.parse(text))
    if len(text) != size or proof is None or (proof.depth, proof.copies) != (d, c):
        raise ArithmeticError("source mismatch")
    zero = "C0" if d % 2 == 0 else "I"
    if proof.state[1] != ("Z" if zero == "C0" else "I"):
        raise ArithmeticError("inconsistent zero answer")
    if proof.numerical_tail is False:
        raise ArithmeticError("unexpected saturation failure")
    g = gcd(d, c)
    # The preceding pair on the ray is admissible only from arity two.
    a, b = d - d//g, c - c//g
    prev = f"{a}/{b}" if a >= 2 else ""
    status = "total" if proof.numerical_tail else "open"
    upper, upper_from = "", ""
    if c >= d:
        upper, upper_from = "E(n)", 2*(d+c+1)
    elif c == d-1 and d >= 3:
        upper, upper_from = f"E({d*d+1}n+2)", 2
    # A ray starting at (3,j) carries the same lower bound up the ray.
    # An open entry inherits that bound only on its successful inputs.
    lower, lower_from, lower_scope = "", "", ""
    j, remainder = divmod(3*c, d)
    if d >= 3 and not remainder and j >= 2:
        delta = 5 if j == 2 else 4 if j == 3 else 3
        lower = f"E(n-{delta})"
        lower_from = delta + 2
        lower_scope = "on success" if status == "open" else "all"
    return dict(bits=size, d=d, c=c, ray=f"{d//g}/{c//g}",
                smaller_pair=prev, at_zero=zero, positive=status,
                lower=lower, lower_from=lower_from, lower_scope=lower_scope,
                upper=upper, upper_from=upper_from, blc=text)


def atlas(limit):
    rows = []
    d = 2
    while bits(d, 1) <= limit:
        c = 1
        while bits(d, c) <= limit:
            rows.append(profile(d, c))
            c += 1
        d += 1
    return sorted(rows, key=lambda row: (row["bits"], row["d"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=200)
    rows = atlas(parser.parse_args().bits)
    writer = csv.DictWriter(sys.stdout, fieldnames=profile(2, 1), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)


if __name__ == "__main__":
    main()
