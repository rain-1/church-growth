"""Report 559. Raw action pairs, including actions mentioning the input.

Only structural filters are used. No bound on the search word and no
assumption that a lambda term normalizes. Python 3.10+, standard library.
"""
from collections import Counter
from functools import cache

from fold557 import shell

X, N, ACTIVE, COPY, ERASE, SINGLE = 1, 2, 4, 8, 16, 32
# SINGLE means a chain of zero or more binders ending at a single leaf.


@cache
def bodies(bits, depth):
    c = Counter()
    j = bits - 2
    if 0 <= j < depth:
        c[1 << j, SINGLE] += 1
    elif j == depth:
        c[0, SINGLE | X] += 1
    elif j == depth+3:
        # g and t cannot occur in an independent action. The index of
        # the input is three positions beyond x, under n, g, t, x.
        c[0, SINGLE | N] += 1
    if bits >= 4:
        for (used, flags), ways in bodies(bits-2, depth+1).items():
            if not (used & 1):
                flags |= ERASE
            elif used.bit_count() >= 3:
                flags |= ACTIVE
            c[used >> 1, flags] += ways
    for p in range(2, bits-3):
        for (u, a), left in bodies(p, depth).items():
            for (v, b), right in bodies(bits-2-p, depth).items():
                flags = (a | b) & ~SINGLE
                if u & v:
                    flags |= COPY
                c[u | v, flags] += left*right
    return c


def survivors(size):
    c = Counter()
    for i in range(2, size-1):
        for (_, a), p in bodies(i, 0).items():
            for (_, b), q in bodies(size-i, 0).items():
                flags = a | b
                if not (a & b & X and flags & ACTIVE and flags & ERASE):
                    continue
                if not (flags & (COPY | N)):
                    continue
                mode = "numeral" if flags & N else "static"
                if flags & SINGLE:
                    c[mode, "wrapper"] += p*q
                else:
                    c[mode, min(i, size-i)] += p*q
    return c


def edge():
    # The equality case with n has no bits left for extra occurrences,
    # nontrivial beta-redexes or binders inside the three-leaf body.
    from itertools import permutations
    x, n = "10", "11110"
    pairs = set()
    for a, b, d in permutations(("10", "110", "1110")):
        for t in ("0101"+a+b+d, "01"+a+"01"+b+d):
            y = "00"*4 + t
            for u, v in ((x, n), (n, x)):
                for f, g in ((x, y), (y, x)):
                    p, q = "01"+u+v, "01"+f+g
                    assert len(shell(p, q)) == 79
                    pairs.update(((p, q), (q, p)))
    return len(pairs)


def main():
    overhead = len(shell("", ""))
    assert overhead == 45
    total = Counter()
    for i in range(4, 80-overhead):
        c = survivors(i)
        if c:
            print(i + overhead, dict(c))
        total.update(c)
    assert total["numeral", 9] == edge() == 96
    assert all(kind == "wrapper" or (mode, kind) == ("numeral", 9)
               for mode, kind in total)
    print("All pairs passing the budget tests (ordered)", dict(total))
    print("At equality with n and no wrapper:", edge(), "syntactic pairs")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
