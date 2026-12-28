"""Sufficient certificates for permuted Church hydras, reports 366 and 367.

python3 hydra_permutation.py --bits 100 > results/hydra-permutations.csv
Only nonidentity orders. Blank entries mean unknown to these rules.
"""
import argparse
import csv
from itertools import permutations
import sys

import blc
from hydra_family import bits
from hydra_programs import operator, program


def height_two(d, c, order):
    """Residual lambdas at height 2, any base t >= 2. None is inconclusive."""
    order = tuple(order)
    operator(d, c, order=order)
    if d < 3 or c > d:
        return None
    for j, i in enumerate(order, 1):
        if i <= max(1, c-1):
            remaining = j - c + 1 - int(i == 1)
            return remaining if remaining > 0 else None


def cycle(order, i, stride=1):
    """Orbit of i under a power of the slot permutation."""
    result = [i]
    while True:
        for _ in range(stride):
            i = order.index(i) + 1
        if i == result[0]:
            return result
        result.append(i)


def countdown(order):
    """One copy. Return (cycle length, first return slot) or None.

    Positive result proves nonnumerical full NFs for all heights, bases >= 2.
    Earlier stacks must rotate on disjoint orbits during a restart.
    """
    order = tuple(order)
    operator(len(order)+1, 1, order=order)
    orbit = cycle(order, 1)
    if len(orbit) == 1:
        return None
    s = min(orbit[1:])
    seen = set()
    for i in range(2, s):
        if i in seen:
            return None
        seen.update(cycle(order, i, len(orbit)))
    return len(orbit), s


def swap_bits(h, t):
    """Exact unshared BLC output size of the 54-bit swap, h,t >= 2.

    Returns (constant, coefficient, base, exponent) for a + b * t**e.
    The final power can be much too large to materialize.
    """
    if any(type(n) is not int or n < 2 for n in (h, t)):
        raise ValueError("need height and base >= 2")
    m, r = 5*t+6, t**t
    length = (h-1)//2
    count = t**length

    def q(k):
        return m+25*k-6

    initial = m + (t-1)*sum(q(k) for k in range(1, h, 2))
    digit_sum = count*(t-1)//2 if length else 0
    copies = (count-1)*(m-5) + digit_sum*sum(q(2*i) for i in range(1, length+1))
    wraps = sum((t**(length-i+1)-1)*q(2*i-1) for i in range(1, length+1))
    final = initial + (r-1)*copies + (t-1)*wraps
    return m, final-5, t, r


def atlas(limit):
    rows = []
    d = 3
    while bits(d, 1) <= limit:
        c = 1
        while bits(d, c) <= limit:
            slots = tuple(range(1, d))
            for order in permutations(slots):
                if order == slots:
                    continue
                text = blc.encode(program(d, c, order=order))
                if len(text) != bits(d, c):
                    raise ArithmeticError("wrong BLC size")
                residual = height_two(d, c, order)
                proof = countdown(order) if c == 1 else None
                rows.append(dict(bits=len(text), d=d, c=c,
                                 order=" ".join(map(str, order)),
                                 binders_at_two=residual or "",
                                 all_h_t_ge_2="nonnumeral" if proof else "",
                                 cycle_length=proof[0] if proof else "",
                                 return_slot=proof[1] if proof else "",
                                 blc=text))
            c += 1
        d += 1
    return sorted(rows, key=lambda row: (row["bits"], row["d"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=100)
    rows = atlas(parser.parse_args().bits)
    writer = csv.DictWriter(sys.stdout, fieldnames=atlas(54)[0], lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)


if __name__ == "__main__":
    main()
