"""Infer the eventual G-depth of a Cascade record. See report 628b."""
from typing import NamedTuple

import blc
from proof37 import homogeneous
from ranges import program
from symbolic import app
from updates628 import method


def tree(t):
    """Render an arbitrary index tree symbolically. Never evaluate its index."""
    if t == 0:
        return "u"
    return "(" + tree(t[1]) + "^" + tree(t[0]) + ")"


class Window(NamedTuple):
    period: int
    clocks: tuple
    seed: str

    def depth(self):
        return "*".join(self.clocks) + "/4"


def window(t):
    if not method(t):
        return None
    clock, seed = t[0]
    clocks = []
    while app(clock) and homogeneous(clock[0]):
        clocks.append(tree(clock[0]))
        clock = clock[1]
    # At even inputs, each composite clock and any pair of bare clocks
    # already contribute both factors of two needed for a hit.
    return Window(4 if clocks == ["u"] else 2, tuple(clocks), tree(seed))


CASES = {
    (37, 17237920): Window(4, ("u",), "u"),
    (41, 185216912): Window(4, ("u",), "(u^u)"),
    (41, 205985477): Window(2, ("u", "u"), "u"),
    (41, 207465901): Window(2, ("(u^u)",), "u"),
}


def check():
    for (bits, rank), expected in CASES.items():
        w = window(blc.parse(program(bits, rank)))
        assert w == expected
        print(bits, rank, "last hit u multiple of", w.period,
              "seed", w.seed, "eventual G-depth", w.depth())
    print("Window endpoints and asymptotic comparisons by induction in 628b.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    check()
