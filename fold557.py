"""Report 557. Exact census of normal open actions in the standard binary fold.

Enumerate every unordered pair with the free placeholder present, distinct
nonidentity actions, and a shell of at most 79 bits. Alpha-equivalence uses
de Bruijn syntax. No reduction cutoff or path-length cutoff is involved.
"""
from collections import Counter
from functools import cache
from typing import NamedTuple

# Independent necessary conditions for supplying arbitrary SK trees.
ERASE, COPY, OPERAND, SCOPE = 1, 2, 4, 8


class Pattern(NamedTuple):
    bits: str
    # De Bruijn indices with at least one free occurrence, and at least two.
    used: int
    repeated: int
    flags: int


@cache
def normal(cost, depth=0, neutral=False):
    """The parameter x is at index depth. A neutral term has variable head."""
    out = []
    i = cost-2
    if 0 <= i <= depth:
        out.append(Pattern("1"*(i+1)+"0", 1 << i, 0, 0))
    if not neutral and cost >= 4:
        for t in normal(cost-2, depth+1):
            flags = t.flags
            if not (t.used & 1):
                flags |= ERASE
            if t.repeated & 1:
                flags |= COPY
            out.append(Pattern("00"+t.bits, t.used >> 1, t.repeated >> 1, flags))
    # Only ordinary binders can supply external test atoms at run time.
    dynamic = (1 << depth)-1
    for m in range(2, cost-3):
        for f in normal(m, depth, True):
            for a in normal(cost-m-2, depth):
                used = f.used | a.used
                repeated = f.repeated | a.repeated | (f.used & a.used)
                flags = f.flags | a.flags
                if (a.used & dynamic).bit_count() >= 2:
                    flags |= OPERAND
                if (used & dynamic).bit_count() >= 3:
                    flags |= SCOPE
                out.append(Pattern("01"+f.bits+a.bits, used, repeated, flags))
    return tuple(out)


@cache
def actions(cost):
    return tuple(p for p in normal(cost) if p.used)


def shell(l, r):
    # λn.n (λg t x.g (g t l) r) I n n
    def app(f, arg):
        return "01"+f+arg
    g, t, n, identity = "1110", "110", "10", "0010"
    step = "000000"+app(app(g, app(app(g, t), l)), r)
    return "00"+app(app(app(app(n, step), identity), n), n)


def check():
    overhead = len(shell("", ""))
    assert overhead == 45
    masks, shapes, sizes = Counter(), Counter(), Counter()
    # The only smaller action with an occurrence of x is x itself.
    for total in range(10, 80-overhead):
        for i in range(5, total//2+1):
            for l in actions(i):
                for r in actions(total-i):
                    if i == total-i and l.bits >= r.bits:
                        continue
                    mask = l.flags | r.flags
                    masks[mask] += 1
                    if mask != ERASE | COPY | OPERAND | SCOPE:
                        continue
                    assert l.bits == "00110"  # λa.x
                    assert len(shell(l.bits, r.bits)) == total+overhead
                    sizes[total+overhead] += 1
                    if r.bits.startswith("00"):
                        shapes["abstraction"] += 1
                    else:
                        # x T exactly, with no second occurrence of x.
                        assert r.bits.startswith("0110") and not r.repeated
                        shapes["one push"] += 1

    def count(required):
        return sum(n for mask, n in masks.items() if mask & required == required)

    print("Shell overhead", overhead)
    for label, required in [
        ("All", 0), ("Operand", OPERAND),
        ("Operand, erasure", OPERAND | ERASE),
        ("Operand, erasure, copy", OPERAND | ERASE | COPY),
        ("All four", OPERAND | ERASE | COPY | SCOPE),
    ]:
        print(label, count(required))
    print("Source lengths after all four", dict(sorted(sizes.items())))
    print("Shapes of second action", dict(shapes))
    assert count(0) == 464143 and count(OPERAND) == 28419
    assert sizes == {77: 62, 78: 148, 79: 306}
    assert shapes == {"abstraction": 292, "one push": 224}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
