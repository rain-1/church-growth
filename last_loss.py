"""Note 168. Transform missing inputs into losses between two increasing records.

Small finite replays only. A timeout at a stage never proves divergence.
"""

import argparse

import blc
from atlas import numeral
from symbolic import lam, replace


def contract(t):
    """One full leftmost outermost beta step, or None at normal form."""
    if type(t) == int:
        return None
    if lam(t):
        body = contract(t[0])
        return None if body is None else (body,)
    f, x = t
    if lam(f):
        return replace(f[0], x)
    left = contract(f)
    if left is not None:
        return left, x
    right = contract(x)
    return None if right is None else (f, right)


def literal(t):
    """Whether a beta-normal form is literally a Church numeral (no eta)."""
    if not (lam(t) and lam(t[0])):
        return False
    t = t[0][0]
    while type(t) == tuple and len(t) == 2 and t[0] == 1:
        t = t[1]
    return t == 0


def success(f, n, budget, strict):
    t = (f, numeral(n))
    for step in range(budget + 1):
        next_term = contract(t)
        if next_term is None:
            return not strict or literal(t)
        if step == budget:
            return False
        t = next_term


def race(f, through, *, strict=False):
    """Yield (stage, next input, left index, right index) up to a finite cutoff."""
    k = 0
    yield 0, k, 2, 1
    for t in range(1, through + 1):
        advance = success(f, k, t, strict)
        k += int(advance)
        yield t, k, 3 * t + (0 if advance else 2), 3 * t + 1


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("program", nargs="?", default="000101100001100001101010")
    p.add_argument("--through", type=int, default=16)
    p.add_argument("--strict", action="store_true", help="require literal numerals")
    args = p.parse_args()
    if args.through < 0:
        p.error("negative cutoff")
    print("stage,next_input,left,right")
    for row in race(blc.parse(args.program), args.through, strict=args.strict):
        print(*row, sep=",")
