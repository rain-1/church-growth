"""Synthesize a closed product table at the second B level, report 632.

No verdict for the full program. Negative tags are positive composition
powers. Positive tags denote bare letters except for P, a power of A.
"""
from collections import defaultdict

import blc
from blocks_bound import named
from ranges import program

N, P, W = 0, 4, 8
# For each base the offsets mean one, positive even, odd >= 3.
SUCCESSORS = tuple(b+i for b in (N, P, W) for i in (1, 2, 3))
BARE = (W,) + SUCCESSORS
LETTERS = tuple(x for i in BARE for x in (i, -i))
DATA = (N, P) + LETTERS
SOURCE = named(r"\m.m (\a.a (\b\c.c (c a) b)) m")


def parents(x):
    assert x in SUCCESSORS
    return (x-1, x+1) if x % 4 == 2 else (x-1,)


def power(x):
    return P if x == P else -abs(x)


def calls(table, left, right):
    """Union over independent instances, even when both sets coincide."""
    return {z for x in left for y in right for z in table[x, y]}


def pair(table, y, use_laws=True):
    """Bounds for y(y M). The two base ladders use the lemma of 632."""
    t = abs(y)
    if use_laws and 0 < t < W:
        if t == P+1:
            return {-3}
        if t in (1, 3, P+2):
            return {N}
        return {power(v) for v in parents(t)}
    return calls(table, [y], table[y, N])


def obligations(table, use_laws=True):
    # The only P-as-operator call inside W's rule has the exact argument M.
    for y in DATA:
        yield (N, y), {power(y)}
    yield (P, N), {2, 3}
    yield (W, N), {2, 3}
    yield (W, P), {-(P+3)}
    for x in SUCCESSORS:
        yield (x, N), {power(z) for z in parents(x)}
        yield (x, P), calls(table, [2], parents(x))
    for y in LETTERS:
        q = pair(table, y, use_laws)
        if P in q:
            raise ValueError(f"uncontrolled constructor in the pair at tag {y}")
        r = calls(table, [y], table[y, P])
        yield (W, y), calls(table, r, [N])
        for x in SUCCESSORS:
            yield (x, y), calls(table, q, parents(x))

    # Require enclosure of one call and closure under one more call.
    # This proves the bound for every positive exponent, with no cutoff.
    for x in BARE:
        for y in DATA:
            yield (-x, y), table[x, y] | calls(table, [x], table[-x, y])


def synthesize(use_laws=True):
    table = defaultdict(set)
    passes = 0
    while True:
        passes += 1
        before = sum(map(len, table.values()))
        for key, values in obligations(table, use_laws):
            table[key].update(values)
        if sum(map(len, table.values())) == before:
            return dict(table), passes


def verify(table):
    domain = {(x, y) for x in (N,) + LETTERS for y in DATA} | {(P, N)}
    assert table.keys() == domain
    assert all(v and v <= set(DATA) for v in table.values())
    for key, required in obligations(table):
        assert required and required <= table[key], (key, required, table[key])
    for y in LETTERS:
        assert P not in pair(table, y)
    # W_2 y = y(y U) W. A P at the last operator creates A^q W.
    for y in LETTERS:
        for z in calls(table, [y], table[y, P]):
            assert z == P or table[z, W]
    return len(domain)


def check():
    assert blc.encode(SOURCE) == program(37, 17237989)
    table, passes = synthesize()
    print("17237989:", verify(table), "product bounds,",
          sum(map(len, table.values())), "memberships,", passes, "passes")
    print("Every W2 iterate on M normalizes. Full source still open.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
