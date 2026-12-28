"""Swapped hydras. Sufficient rules, no inference from timeouts (368–370).

Number the heads X_0 = M = Church(t), X_{i+1} = H X_i. The canonical
input n uses h=t=n. A separate entrance is T_i = E^[i] E, E = X_1.
"""
import argparse
import csv
from functools import cache
from itertools import product
import sys

import blc
from hydra_permutation import atlas
from hydra_programs import operator, program


def check(*values):
    if any(type(x) is not int or x < 1 for x in values):
        raise ValueError("expected positive integer parameters")


def ladder(c, i, t):
    """T_i M M M, i>=1, t>=2. WHNF divergence persists under any suffix."""
    check(c, i, t)
    if t >= 2 and c >= 2 and t % 2 == i % 2 == 0:
        return "whnf-diverges"
    return "unknown"


def classify(c, h, t):
    """X_h M M M with independent nonnegative height and positive base."""
    check(c, t)
    if type(h) is not int or h < 0:
        raise ValueError("expected nonnegative integer height")
    if h <= 1:
        return "numeral"
    if c == 1:
        return "numeral" if t == 1 else "nonnumeral"
    if t == 1:
        if c >= 3:
            return "numeral"
        result = unit_clear(h, 0, 0, 0)
        if result is None:
            return "whnf-diverges"
        return "numeral" if result == (0, 0, 0) else "nonnumeral"
    if h == 2 or c in (2, 3):
        # The ladder entrance has the parity of c on even bases.
        if t % 2 == 0:
            return ladder(c, c, t)
    return "unknown"


def ladder_program(c):
    """λm.(λe.m e e) (H m) m m m. See 369."""
    check(c)
    seed = operator(3, c, order=(2, 1)), 0
    z = (((1, 0), 0),), seed
    return ((((z, 0), 0), 0),)


def decide(bits, n):
    """Recognize the canonical and ladder sources exactly. Never extrapolate."""
    if type(n) is not int or n < 0:
        raise ValueError("need a natural input")
    term = blc.parse(bits)
    for offset, build in [(47, lambda c: program(3, c, order=(2, 1))),
                          (58, ladder_program)]:
        c, rem = divmod(len(bits)-offset, 7)
        if c < 1 or rem or term != build(c):
            continue
        if offset == 47:
            return classify(c, n, n) if n else "nonnumeral"
        return ladder(c, n, n) if n else "unknown"
    return "unknown"


@cache
def unit_table():
    """Least successful returns on four bare labels for t=1, c=2.

    Each row maps (head,a,b,y) to (u,v), leaving y and the suffix in
    place. Label 4 means >=4. Never interpret a non-fixed point as proof.
    """
    cap = 4
    states = list(product(range(cap+1), repeat=4))
    table = {state: {state[1:3]} if state[0] == 0 else set() for state in states}
    while True:
        additions = []
        for state in states:
            i, a, b, y = state
            if i == 0:
                continue
            for j in ((cap-1, cap) if i == cap else (i-1,)):
                for p, q in table[y, j, j, b]:
                    for r, s in table[p, q, b, a]:
                        for pair in table[r, s, a, y]:
                            if pair not in table[state]:
                                additions.append((state, pair))
        if not additions:
            break
        for state, pair in additions:
            table[state].add(pair)
    # The only nondeterministic decrement is never used in a finite proof.
    if any(len(v) > 1 or (k[0] == cap and v) for k, v in table.items()):
        raise ArithmeticError("cannot lift the abstract returns exactly")
    return {k: next(iter(v)) for k, v in table.items() if v}


def unit_clear(i, a, b, y):
    """Exact capped three-letter return or None for a divergent quartet."""
    state = i, a, b, y
    if any(type(x) is not int or x < 0 for x in state):
        raise ValueError("labels must be nonnegative integers")
    key = tuple(min(x, 4) for x in state)
    pair = unit_table().get(key)
    return None if pair is None else (*pair, key[3])


def two_copy_cost(r, n, length):
    """One T_2 return. Parameters stand for towers of heights 3, 4 and 6.

    Independent small integers are useful for replaying the identities.
    Output is the number of E contractions and net extra stack arguments.
    """
    check(r, n, length)
    if r < 2 or n % 2 or length % 2:
        raise ValueError("need r >= 2 and even n and length")
    turns = length//2 - 1
    steps = 1 + n//2*(r+2) + turns*(n//2*(r+3)-1)
    growth = n//2*(5*r+2)-9 + turns*(n//2*(5*r+2)-4)
    return steps, growth


def replay(c, index, powers, limit=1_000_000):
    """Run the opaque E head rule, compressing each maximal M prefix.

    powers[k] supplies the index of the left-associated word of k M's.
    Test substitutions need not be actual towers. Stop on first return
    to T_index M M M. Never used to infer divergence from a step limit.
    """
    check(c, index, limit)
    if c < 2:
        raise ValueError("need at least two copies")
    for value in powers.values():
        check(value)
    target = 1
    for _ in range(index):
        target = 1, target
    head = target
    stack = [0]*3
    steps = 0
    while steps < limit:
        while type(head) is tuple:
            head, arg = head
            stack.append(arg)
        if head == 0:
            k = 1
            while stack and stack[-1] == 0:
                k += 1
                stack.pop()
            if len(stack) < 2:
                raise ValueError("no second operand for a tower")
            op, head = stack.pop(), stack.pop()
            for _ in range(powers[k]):
                head = op, head
            continue
        if head != 1 or len(stack) < 3:
            raise ValueError("no saturated E head")
        if steps and len(stack) >= 4 and stack[-4:-1] == [0]*3 and stack[-1] == target[1]:
            return steps, len(stack)-4
        # E a b y -> y M ... M b a y
        stack[-1], stack[-2] = stack[-2], stack[-1]
        head = stack[-3]
        stack.extend([0]*c)
        steps += 1
    raise TimeoutError("no return within budget")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, default=100)
    parser.add_argument("--blc", help="check a canonical or ladder source at --input")
    parser.add_argument("--input", type=int)
    args = parser.parse_args()
    if args.blc is not None or args.input is not None:
        if args.blc is None or args.input is None:
            parser.error("--blc and --input must be used together")
        print(decide(args.blc, args.input))
        return
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["bits", "copies", "diagonal_2", "all_even_inputs_ge_2",
                     "odd_inputs_ge_3", "even_ladder_even_base", "blc"])
    for row in atlas(args.bits):
        if row["d"] != 3:
            continue
        c = row["c"]
        # For c>3 we have no height reduction beyond h=2.
        even = classify(c, 4, 4) if c <= 3 else "unknown"
        odd = "nonnumeral" if c == 1 else "unknown"
        writer.writerow([row["bits"], c, classify(c, 2, 2), even, odd,
                         ladder(c, 2, 2), row["blc"]])


if __name__ == "__main__":
    main()
