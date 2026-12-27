"""Exact word action for the 47-bit hierarchy, with optional saturation.

Letters are nonnegative operator levels in right-associated order.
A(u,v) counts copies of u[-1] to prepend to v. See notes 311–314.
"""
import argparse
from collections import Counter
from functools import cache
from itertools import chain, product, repeat


def rank(u, v, copies=2):
    """Polynomial in omega, as a descending tuple of exponents with repeats."""
    j, h = u[-1], v[-1]
    exps = [j, h]
    if len(u) > 1 and u[0] == 0:
        exps.append(0)
    start = 0
    while start < len(v)-1 and v[start] == j:
        start += 1
    for i in u[:-1] + v[start:-1]:
        if i:
            exps.extend((i-1,) * (2 if copies == 2 else 3))
    return tuple(sorted(exps, reverse=True))


def split(u):
    """Strip the complete initial zero block without removing the endpoint."""
    k = 0
    while k < len(u)-1 and u[k] == 0:
        k += 1
    return k, u[k:]


def transition(u, v, case, count=0):
    """A recursive call shape. Lengths can be arbitrary in the rank proof."""
    if case == "iterate":
        return split(u)[1], (u[-1],) * count + v
    lo = u[0]-1
    if case == "first":
        return v, (lo,)
    if case == "second":
        return (v[-1],) * count + (lo,), (lo,)
    if case == "extra":
        return (lo,) * (count+1), (lo,)
    if case == "coefficient":
        return (lo,) * (count+1), u[1:]
    if case == "finish":
        return (lo,) * count + u[1:], v
    raise ValueError(case)


def _check(child, parent, copies):
    if not rank(*child, copies) < rank(*parent, copies):
        raise ArithmeticError(("nondecreasing call", parent, child))


def action(n, u, v, *, cap=None, copies=2):
    """Return A(u,v), or min(A(u,v), cap) with a positive integer cap.

    Only try small instances without a cap. No step limit is used to infer
    a numerical result. Every recursive edge taken is checked for descent.
    """
    if type(copies) is not int or copies < 2:
        raise ValueError("the word action requires at least two copies")
    if type(n) is not int or n < 1:
        raise ValueError("the word action requires n >= 1")
    if cap is not None and (type(cap) is not int or cap < 1):
        raise ValueError("positive cap required")
    u, v = tuple(u), tuple(v)
    if not u or not v or any(type(i) is not int or i < 0 for i in u+v):
        raise ValueError("expected two nonempty words of nonnegative levels")

    @cache
    def visit(a, b):
        if len(a) == 1:
            return 1
        # A(a,b) >= n ** (len(a)-1). Use a capped product for huge words.
        if cap is not None:
            lower = 1
            for _ in a[:-1]:
                lower *= n
                if lower >= cap:
                    return cap

        def call(case, count=0):
            child = transition(a, b, case, count)
            _check(child, (a, b), copies)
            return visit(*child)

        if a[0] == 0:
            k, _ = split(a)
            if k == len(a)-1:
                return n**k
            total = 0
            for _ in range(n**k):
                total += call("iterate", total)
                if cap is not None and total >= cap:
                    return cap
            return total
        t = call("first")
        for case in chain(("second",), repeat("extra", copies-2), ("coefficient", "finish")):
            if t == cap:
                return cap
            t = call(case, t)
        return t

    try:
        return visit(u, v)
    finally:
        visit.cache_clear()


def embeds(small, large):
    """The endpoint-preserving word order of note 312."""
    if not small or not large or small[-1] > large[-1]:
        return False
    remaining = iter(large[:-1])
    return all(any(x <= y for y in remaining) for x in small[:-1])


def bound_index(u, v, copies=2):
    """Cantor exponents for 8 * rank(u,v) + 6, with 8 on the left."""
    r = rank(u, v, copies)
    return r + (0,) * (7*r.count(0)+6)


def capped_index(n, height, cap, *, copies=2):
    """Return min(index(X_height M M), cap) for positive n, height and cap."""
    if any(type(x) is not int or x < 1 for x in (n, height, cap)):
        raise ValueError("positive parameters required")
    if type(copies) is not int or copies < 2:
        raise ValueError("at least two copies required")
    if n == 1 or cap == 1:
        return 1
    # X_i M is the word (i,0). Its action on M gives the index exponent.
    b = action(n, (height, 0), (0,), cap=cap, copies=copies)
    if b >= cap:
        return cap
    # n^(n^b) in two capped exponentiations.
    for _ in range(2):
        t = 1
        for _ in range(b):
            t *= n
            if t >= cap:
                return cap
        b = t
    return b


def audit(levels=4, length=3, counts=(1, 2, 9), *, copies=2):
    """Test local rank inequalities independently of attainable word lengths."""
    words = [w for k in range(1, length+1) for w in product(range(levels), repeat=k)]
    tally = Counter()
    for u in words:
        if len(u) == 1:
            continue
        if u[0] == 0:
            cases = [("iterate", k) for k in (0, *counts)]
        else:
            cases = [("first", 0)] + [(c, k) for c in ("second", "coefficient", "finish")
                                      for k in counts]
            if copies > 2:
                cases.extend(("extra", k) for k in counts)
        for v in words:
            for case, k in cases:
                _check(transition(u, v, case, k), (u, v), copies)
                tally[case] += 1
    return tally


def audit_cut(n, j, count):
    """Check the six priced calls of note 314 with a sample intermediate length.

    Exponents are arbitrary finite integers. We do not compute X_j itself.
    Vary count independently of n and j to stress large intermediate words.
    """
    if n < 16 or j < 3 or count < 1:
        raise ValueError("the doubled cut requires n >= 16, j >= 3, count >= 1")
    top = (j,)*(n+1), (0,)
    # The first two calls return 1 and n exactly.
    if action(n, *transition(*top, "first")) != 1 or action(n, *transition(*top, "second", 1)) != n:
        raise ArithmeticError("unexpected startup count")
    third = transition(*top, "coefficient", n)
    branch = (j,) + (j-1,)*(2*n-1) + (j-2,)*(2*n)
    if rank(*third) != branch:
        raise ArithmeticError("second fundamental sequence mismatch")
    gamma = branch[:-1]
    if not gamma+(0,) < branch or max(Counter(gamma+(0,)).values()) >= 2*n:
        raise ArithmeticError("bad coefficient at 2n")
    calls = [transition(*third, kind, count)
             for kind in ("first", "second", "coefficient", "finish")]
    calls.extend((transition(*top, "finish", count), ((j,)*count+(0,), (0,))))
    for child in calls:
        if not bound_index(*child) < gamma:
            raise ArithmeticError(("cut failed", n, j, child))
    return len(calls)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true")
    args = parser.parse_args()
    if args.audit:
        for copies in (2, 3):
            checks = audit(copies=copies)
            print(copies, "copies:", sum(checks.values()), "descending calls", dict(checks))
        total = sum(audit_cut(n, j, a) for n in (16, 17, 40, 100)
                    for j in (3, 4, n-1, n+1, 1000) for a in (1, 2, n, 2*n, 1000))
        print("Doubled row cut:", total, "priced calls below the separating ordinal")
    for u in ((0,), (0, 0), (1, 0), (1, 1), (2, 0)):
        v = (0,)
        t = action(2, u, v, cap=1000)
        print(u, v, "copies", t if t < 1000 else ">=1000", "rank exponents", rank(u, v))
