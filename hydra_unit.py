"""Exact costs with Church-one seeds and a family of window obstructions.

A move is one raw combinator step, including saving an outer numeral.
See note 323 for the proof, the range of the algorithm and the construction.
"""
from functools import cache

import hydra_forcing as hf
import hydra_stack as hs


def unit_steps(tree, d=3, c=2):
    """Count all moves on a saturated tree, with every numerical index one."""
    if d < 1 or c < 1:
        raise ValueError("positive depth and copy count required")

    def saturated(t, levels):
        return levels == 0 or (
            not t[0] and all(saturated(u, levels-1) for u in t[1]))

    if not saturated(tree, d):
        raise ValueError("missing numerical arguments")

    @cache
    def weight(t):
        if t[0] < 0:
            raise ValueError("negative atom")
        return (c+1)**t[0] + sum(map(weight, t[1]))

    @cache
    def clear(frames):
        total = sum(map(weight, frames))

        def call(context, target):
            nxt = context[-d:] + (target,)
            if sum(map(weight, nxt)) >= total:
                raise ArithmeticError("frame measure failed to decrease")
            return clear(nxt)

        above, (b, children) = frames[:-1], frames[-1]
        if children:
            rest = b, children[:-1]
            return call(above+(rest,), children[-1]) + call(above, rest)
        if b == 0:
            return 1
        low = hs.leaf(b-1)
        # Clear the copy first, then the new frames from right to left.
        count = 1 + call(above+(low,)*c, above[0])
        for i in reversed(range(c)):
            count += call(above+(low,)*i, low)
        return count

    # Virtual ancestors support the very short initial calls. No positive
    # head can copy one. Stop before removing the actual final root.
    return clear((hs.leaf(0),)*d + (tree,)) - 1


def block(j):
    """Zero root with a 01 branch and j later 002 branches."""
    if j < 0:
        raise ValueError("negative block length")
    return 0, (hs.initial(1, 1),) + (hs.initial(2, 2),)*j


def component(padding, j):
    if padding < 4:
        raise ValueError("the components need separate numerical stems")
    t = block(j)
    # P^j 0001 ends in 001 through the first child of the block.
    for digit in reversed("0"*padding + "00110"*j + "0"):
        t = int(digit), (t,)
    return t


def barrier(memory):
    """One saturated tree with all five phases. Share the zero root."""
    if memory < 3:
        raise ValueError("expected at least three ancestors")
    j = (memory+5)//5  # ceil((memory+1)/5)
    branches = tuple(component(a, j)[1][0] for a in range(4, 9))
    return 0, branches


def prefix_events(memory):
    """Take j+1 consecutive real moves at the start of each component.

    With index one, preceding components clear without changing their
    left siblings. No copied context in these prefixes reaches the root.
    """
    t = barrier(memory)
    for count in reversed(range(1, len(t[1])+1)):
        u = 0, t[1][:count]
        for _ in range((memory+5)//5 + 1):
            v, _ = hs.raw_step(u, 3, 2, 1)
            yield hf.Event(u, v, hs.head(u))
            u = v


def obstruction(memory):
    rows = hf.cycle(prefix_events(memory), memory)
    if not rows:
        raise ArithmeticError("missing obstruction")
    return rows


if __name__ == "__main__":
    print("height, raw moves with index one")
    for h in range(1, 11):
        print(h, unit_steps(hs.initial(h, 3)))
    print("ancestors, moves to termination, cycle length, strict edges")
    for k in (3, 6, 12, 24, 50):
        cycle = obstruction(k)
        print(k, unit_steps(barrier(k)), len(cycle), sum(r[2] for r in cycle))
