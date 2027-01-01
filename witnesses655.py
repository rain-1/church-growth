"""Pointwise full beta-normal-form size witnesses. See report 655.

Compile the symbolic bounds for the mixed-output programs without reducing
their giant answers. The proof of the bounds is mathematical, not a result
of running this file. Expressions in the bounds measure unshared BLC bits.
"""

from typing import NamedTuple

import blc
from blocks_bound import named

SOURCES = {
    29: r"D (\t\a.a t a a)",
    32: r"\m.m (\a.a (\b\c.c b) m) m",
    34: r"\m.m (\a.a (\b\c.c b m)) m",
    37: r"\m.m (\a.a a (\b\c.c b a)) m",
    41: r"\m.m (\h\f\y.y h f y) m m m",
    45: r"\m.m (m (\h\f\y.y h f y)) m m m",
    61: r"\m.m (\g\a\b\y.y g g a b y) m m m m",
    69: r"\m.m (m (\g\a\b\y.y g g a b y)) m m m m m",
}
PROGRAMS = {size: named(src) for size, src in SOURCES.items()}


class Bound(NamedTuple):
    """Both inequalities strict. An endpoint (d,x) means 5 f^[d](x) + 6."""

    row: str
    lower: tuple
    upper: tuple | None
    eventual_upper: tuple | None = None


def bounds(term, n):
    """Return a proved pointwise size interval, or None outside the rules."""
    if n < 17:
        return None
    if term == PROGRAMS[32]:
        rounds = 2 if n % 2 else n // 3
        return Bound("omega", (rounds, n), (rounds, n + 1))
    if term == PROGRAMS[34]:
        rounds = (n + 1) // 4 if n % 2 else n // 3
        return Bound("omega*2", (rounds - 1, n), (rounds, n))
    if term == PROGRAMS[37]:
        if n % 2:
            # No effective cutoff here for the odd upper bound.
            return Bound("omega*2", (1, n), None, (2, n))
        return Bound("omega*2", (n // 2, n), (n // 2 + 1, n))
    return None


def reversal_bits(n, height, weight):
    if n < 0 or height < 0 or weight < 1:
        raise ValueError((n, height, weight))
    if not height:
        return 5 * weight + 6
    return 4 + weight * (2 + 5 * n + 6 + 6 * (height - 1))


def fixed_bits(n, phase, index):
    """index is p on numeral/power/G, and the level k on H."""
    if n < 2 or index < 1:
        raise ValueError((n, index))
    b = 5 * n + 6
    return {
        "numeral": 5 * index + 6,
        "power": 4 + index * (b + 9),
        "G": b + 13 + index * (b + 8),
        "H": b + index * (b + 8),
    }[phase]


def check():
    for length, t in PROGRAMS.items():
        s = blc.encode(t)
        assert len(s) == length and blc.parse(s) == t
    for n in range(17, 1001):
        assert (n - 1) // 2 >= 4
        assert n * 2 ** ((n - 1) // 2 - 4) >= n
        assert 4 * ((n - 1) // 2) >= 2 * n - 4
        assert n * 2 ** (n - 2) > 2 * n + 5
        assert (8 * n - 1) // 4 >= 2 * n - 1
        assert n**n > 8 * n
        assert (n - 2) // 4 >= 2


if __name__ == "__main__":
    check()
    for size, term in PROGRAMS.items():
        print(size, blc.encode(term))
    for n in range(17, 29):
        print(n, *(bounds(PROGRAMS[size], n) for size in (32, 34, 37)))
