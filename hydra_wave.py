"""A return count on the actual height-five path. See note 326."""
from dataclasses import dataclass

import hydra_stack as hs


@dataclass(frozen=True)
class Count:
    first: int
    ones: int
    zeros: int
    full: int
    copies: int


def counts(n, width):
    """From the rightmost 1 in the tail 0 0 2 1[1 ... 1]."""
    if n < 2 or width < 2:
        raise ValueError("need two or more copies and two or more children")
    # q terminal zeros in a three-zero path. Before terminal k there
    # are as many internal moves as positive powers of n dividing k,
    # counting the first n such powers when k is zero.
    q = n**n
    j = 2 + (n*q-1)//(n-1)
    power = n**q
    cost = sum((power-1)//(n**(n**i)-1) for i in range(n+1))
    first = width*j + 2+n
    full = (width-1)*j + 2 + cost + power*j
    return Count(first, (n-1)*q*width, (n-1)*n, full, (n-1)*q*power)


def start(width):
    t = 1, (hs.leaf(1),)*width
    for b in (2, 0, 0):
        t = hs.apply(t, hs.leaf(b))
    return t


def prefix(width=5):
    """Literal at five. For larger widths use the projection in note 326."""
    if width < 5:
        raise ValueError("the prefix projection requires width at least five")
    t = hs.initial(5, 3)
    for _ in range(29):
        t, _ = hs.raw_step(t, 3, 2, 5)
    path = hs.head(t)
    if len(path) != 48 or hs.at(t, path) != hs.leaf(0):
        raise ArithmeticError("expected a zero at depth 48")
    t, _ = hs.raw_step(t, 3, 2, width)
    v = hs.at(t, hs.head(t)[:43])
    if v != start(width):
        raise ArithmeticError("unexpected suffix after move 30")
    return v


def replay_first():
    a = counts(5, 5)
    t = prefix()
    for _ in range(a.first):
        t, _ = hs.raw_step(t, 3, 2, 5)
    if hs.head(t) != (0, 0, a.ones+a.zeros):
        raise ArithmeticError("wrong return depth or width")
    family = hs.at(t, (0, 0))[1]
    if ([u[0] for u in family] != [1]*a.ones + [0]*(a.zeros+1)
            or family[-1] != hs.leaf(0)):
        raise ArithmeticError("wrong return family")
    return a


if __name__ == "__main__":
    a = replay_first()
    print("first zero at depth 46 after", 30+a.first, "moves")
    print("waiting at depth 46", a.ones, "ones and", a.zeros, "zeros")
    for label, value in (("moves through second checkpoint", 30+a.full),
                         ("earlier children at depth 44", a.copies)):
        s = str(value)
        print(label, len(s), "digits, starting with", s[:15])
