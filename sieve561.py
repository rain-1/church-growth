"""Finish the short-program census in report 561. Python 3.10+."""
import csv
import sys
from collections import Counter, defaultdict
from pathlib import Path

import blc
from importlib import import_module

lc = import_module("paper.93.check")


def misses_input(t):
    """0-CFA. Can P applied to a fresh atom ever return that head?"""
    bodies, slots = defaultdict(set), defaultdict(set)
    atom = 0

    def add(family, key, values):
        nonlocal changed
        if not values <= family[key]:
            changed = True
            family[key].update(values)

    def apply(heads, values):
        result = set()
        for site in heads:
            if site == atom:
                result.add(atom)
            else:
                add(slots, site, values)
                result.update(bodies[site])
        return result

    def walk(u, site, env):
        if type(u) is int:
            return set(slots[env[u]])
        if len(u) == 1:
            add(bodies, site, walk(u[0], 2*site, (site,) + env))
            return {site}
        return apply(walk(u[0], 2*site, env), walk(u[1], 2*site+1, env))

    while True:
        changed = False
        if atom in apply(walk(t, 1, ()), {atom}):
            return False
        if not changed:
            return True


def closed(t, depth=0):
    if type(t) is int:
        return t < depth
    return all(closed(u, depth + (len(t) == 1)) for u in t)


def affine(t):
    def mask(u):
        if type(u) is int:
            return 1 << u
        if len(u) == 1:
            return mask(u[0]) >> 1
        a, b = map(mask, u)
        return -1 if a & b else a | b
    return mask(t) == 0


def restricted(t):
    def mask(u):
        if type(u) is int:
            return 1 << u
        if len(u) == 1:
            v = mask(u[0])
            return -1 if v & 1 and v.bit_count() >= 3 else v >> 1
        return mask(u[0]) | mask(u[1])
    return mask(t) == 0


def append(t):
    # λm.m (λa.a B) X. B uses m at most, never a.
    if len(t) != 1 or type(t[0]) != tuple or len(t[0]) != 2:
        return
    q, seed = t[0]
    if type(q) != tuple or len(q) != 2 or q[0] != 0:
        return
    f = q[1]
    if type(f) != tuple or len(f) != 1:
        return
    u = f[0]
    if type(u) != tuple or len(u) != 2 or u[0] != 0:
        return
    # Drop the binder for a only if B is independent of it. B may use m.
    def uses_a(x, depth=0):
        if type(x) is int:
            return x == depth
        return any(uses_a(y, depth + (len(x) == 1)) for y in x)
    if uses_a(u[1]):
        return
    b = lc.subst(u[1], lc.I)
    if closed(b) and affine(b) and seed in (0, (1,)):
        return "affine"
    # Replace the input numeral by I only in the capture test. Neither
    # has a binder capturing two other variables. This is a syntax test.
    b, x = lc.subst(b, lc.I), lc.subst(seed, lc.I)
    if not restricted(b):
        return
    # Use only explicit seed lambdas, never inspect the dummy input.
    count = 0
    while type(seed) == tuple and len(seed) == 1:
        count += 1
        seed = seed[0]
        if count > 6:
            return
        x = lc.subst(x[0], b)
        if restricted(x):
            return "restricted"


def contract(t):
    """One parallel pass, exactly as in refine44.h."""
    if type(t) is int:
        return t
    if len(t) == 1:
        return (contract(t[0]),)
    f, a = t
    if type(f) == tuple and len(f) == 1:
        return lc.subst(f[0], a)
    return contract(f), contract(a)


def rank(t, depth=0):
    size = len(blc.encode(t))
    count = lambda b, d: blc.count("bits", b, d)
    if type(t) is int:
        return 0
    earlier = int(size <= depth+1)
    if len(t) == 1:
        return earlier + rank(t[0], depth+1)
    earlier += count(size-2, depth+1)
    k = len(blc.encode(t[0]))
    earlier += sum(count(i, depth)*count(size-2-i, depth) for i in range(2, k))
    return earlier + rank(t[0], depth)*count(size-2-k, depth) + rank(t[1], depth)


def classify(row):
    t = blc.parse(row["program"])
    assert closed(t) and blc.encode(t) == row["program"]
    assert len(row["program"]) == int(row["bits"]) and int(row["rank"]) == rank(t)
    cuts = [t]
    for _ in range(12):
        if blc.encode(cuts[-1]) == row["reduct"]:
            break
        cuts.append(contract(cuts[-1]))
    assert blc.encode(cuts[-1]) == row["reduct"]
    for u in cuts:
        tag = append(u)
        if tag:
            return tag
        if misses_input(u):
            return "flow"
    return "open"


def main(root):
    with (root/"count.csv").open() as source:
        counts = {int(row["bits"]): row for row in csv.DictReader(source)}
    assert sorted(counts) == list(range(4, max(counts)+1))
    by_size = defaultdict(Counter)
    last = (-1, -1)
    with (root/"frontier.csv").open() as source, (root/"remaining.csv").open("w") as out:
        rows = csv.DictReader(source)
        write = csv.DictWriter(out, rows.fieldnames, lineterminator="\n")
        write.writeheader()
        for row in rows:
            n, r = int(row["bits"]), int(row["rank"])
            assert (n, r) > last and n in counts
            last = (n, r)
            tag = classify(row)
            by_size[n][tag] += 1
            if tag == "open":
                write.writerow(row)
    cumulative = 0
    for n, row in counts.items():
        total = blc.count("bits", n)
        assert int(row["total"]) == total == sum(map(int, list(row.values())[2:]))
        cumulative += total
        assert by_size[n].total() == int(row["open"])
        if by_size[n]:
            print(n, total, dict(by_size[n]))
        if n <= 39:
            assert not by_size[n]["open"]
        if n == 39:
            print("Through 39", cumulative)
    print("Through", max(counts), cumulative)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path("results/choice561"))
