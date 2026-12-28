"""Report 372. Elementary tower heights of one-copy countdown permutations.

The growth parameter is unshared BLC size of the full normal form, not
a numeral value. A missing verdict makes no claim about the order.
"""
from collections import Counter
from itertools import accumulate

from hydra_permutation import atlas, countdown, cycle


def tier(order):
    """Integer s for exp_s(n) <= size(n) <= exp_s(poly(n)) eventually."""
    proof = countdown(order)
    return proof[1] if proof else None


def compare(left, right):
    """Eventual running-max comparison. Unknown for different orders tied in tier."""
    left, right = tuple(left), tuple(right)
    a, b = tier(left), tier(right)
    if a is None or b is None:
        return None
    if left == right:
        return 0
    return None if a == b else (a > b) - (a < b)


def _small_power(x, y, limit):
    """Saturate at limit+1 without first constructing the power."""
    r = 1
    while y:
        if y % 2:
            r = min(limit+1, r*x)
        x = min(limit+1, x*x)
        y //= 2
    return r


def _place(j, base):
    """Zero-based position of the lowest nonzero digit."""
    i = 0
    while j % base == 0:
        i += 1
        j //= base
    return i


def sweeps(order, h, t, limit=100000):
    """Exact counts of top-level events in the initial successive sweeps.

    Only intermediate rotation lists are materialized. Raises OverflowError
    if any count exceeds limit. A count is not the number of beta steps.
    """
    order = tuple(order)
    proof = countdown(order)
    if not proof or any(type(x) is not int or x < 2 for x in (h, t, limit)):
        raise ValueError("need a countdown permutation and h, t, limit >= 2")
    period, s = proof
    digits = (h-1)//period
    base = t
    weights = None
    counts = []
    for i in range(1, s):
        # If base was saturated earlier, even one digit exceeds the bound.
        length = _small_power(base, digits, limit+1)-1
        if length > limit:
            raise OverflowError(f"sweep {i} exceeds {limit} events")
        counts.append(length)
        if i+1 == s:
            break
        orbit = len(cycle(order, i+1))
        places = (_place(j, base) for j in range(1, length+1))
        changes = ((period*(k+1) for k in places) if weights is None
                   else (weights[k] for k in places))
        weights = [x for x in accumulate(changes) if x % orbit == 0]
        digits = len(weights)
        base = _small_power(t, base, limit+1)
    return tuple(counts)


def summary(limit=100):
    return Counter(tier(tuple(map(int, row["order"].split())))
                   for row in atlas(limit) if row["all_h_t_ge_2"])


if __name__ == "__main__":
    for s, count in sorted(summary().items()):
        print(f"tower height {s}: {count}")
