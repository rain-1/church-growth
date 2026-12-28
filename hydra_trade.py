"""Compare direct A_{3,c}(height, base) computations. See reports 377–378, 381–382.

python3 hydra_trade.py 2 4 2 2 3 3
The input is two triples of (copies, height, base). Only c=1,2,3 have
unconditional termination here. The two sides may use different copy counts.
"""
import argparse
from typing import NamedTuple


class Direct(NamedTuple):
    copies: int
    height: int
    base: int


def _power(n, exponent, bound):
    """Truncate n**exponent at bound without constructing a huge power."""
    if exponent >= (bound-1).bit_length():
        return bound
    return min(n**exponent, bound)


def capacity(n, bound):
    """Exact min(bound, Church.Trade.capacity n), for n and bound >= 2."""
    if type(n) is not int or type(bound) is not int or min(n, bound) < 2:
        raise ValueError('bases must be integers from two')
    if n >= bound:
        return bound
    # q = n^p - 2p - 1, p = n^n. For p >= 4, n^p >= 3p+1.
    # q >= p, so p reaching ceil(log2 bound) already suffices.
    limit = (bound-1).bit_length()
    p = _power(n, n, limit)
    if p == limit:
        return bound
    q = _power(n, p, 2*p + 1 + limit) - 2*p - 1
    return _power(n, _power(n, q, limit), bound)


def compare(left: Direct, right: Direct):
    """Return +1 for left larger, -1 for right, 0 for equality, None if open."""
    for term in (left, right):
        if (any(type(i) is not int for i in term) or term.copies < 1
                or term.height < 1 or term.base < 2):
            raise ValueError('need positive copies, positive height and base >= 2')
    # Report 382 (handwritten). At height 3, seed n gives Y_n(n).
    # Thus A_1(3,4) < W_4 <= W_16 = A_2(2,2) < A_1(4,2).
    # Use monotonicity on either side of these two fixed thresholds.
    if left.copies != right.copies and {left.copies, right.copies} == {1, 2}:
        one, two = (left, right) if left.copies == 1 else (right, left)
        if one.height <= 3 and one.base <= 4 and two.height >= 2:
            return 1 if two == left else -1
        if one.height >= 4 and compare(two, Direct(2, 2, 2)) in (-1, 0):
            return 1 if one == left else -1
        return None
    if left.copies == right.copies == 1:
        # One.scale handles larger heights, Trade.larger handles a larger base.
        if left.height >= 4 and right.height <= 3 and right.base <= 4:
            return 1
        if right.height >= 4 and left.height <= 3 and left.base <= 4:
            return -1
        if left == right:
            return 0
        if left.height >= right.height and left.base >= right.base:
            return 1
        if right.height >= left.height and right.base >= left.base:
            return -1
        return None
    if left.copies not in (2, 3) or right.copies not in (2, 3):
        return None
    if left.copies != right.copies:
        two, three = (left, right) if left.copies == 2 else (right, left)
        # Cross.bridge beats this anchor for all two-copy heights >= 3.
        # The recursive comparison uses the same-copy rules only.
        if two.height >= 3 and compare(Direct(3, 2, 2), three) in (0, 1):
            return 1 if two == left else -1
        # Third.improves switches from three copies to two at height 2.
        # The height/base steps of Trade.trade are identical for both
        # copy counts. Spend steps above height 2 on the three-copy side,
        # then switch and spend the remaining steps on the two-copy side.
        if (two.height <= 2 <= three.height and
                compare(Direct(2, three.height, three.base), two) in (0, 1)):
            return 1 if three == left else -1
        return None
    if left.height == right.height:
        return (left.base > right.base) - (left.base < right.base)
    big, small = (left, right) if left.height > right.height else (right, left)
    height, n = big.height, big.base
    while height > small.height:
        # A_{3,c}(height,n) beats A_{3,c}(height-1,m) by Trade.trade.
        # If m has reached the target, Trade.taller handles any spare height.
        m = capacity(n, small.base)
        if m == small.base:
            return 1 if big == left else -1
        height, n = height-1, m
    return None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for side in ('left', 'right'):
        parser.add_argument(side, nargs=3, type=int, metavar=side.upper())
    args = parser.parse_args()
    result = compare(Direct(*args.left), Direct(*args.right))
    print({-1: 'left < right', 0: 'equal', 1: 'left > right', None: 'open'}[result])
