"""Order the clocked reset family. Hand proof and conventions in report 306.

No expansion of a Church numeral. A comparison is six signs, in order of
cutoff modulo six, valid eventually in each residue. None means unknown.
"""
import argparse
from dataclasses import dataclass

import blc
import partial_reset
import towers
from symbolic import app, lam

D = partial_reset.BITS
DELAY = "000101100001100000010110110111000110"
OUTER = "0001100101100001100000010110110111010"
PROBE = blc.encode(partial_reset.source(1))
SEED = "0001011000011000000101101101110011010"
SQUARE = "0001011001100001100000010110110111010"
CLOCK = "0001010110100001100000010110110111010"


def index(t):
    if t == 0:
        return towers.N
    if app(t):
        a, b = map(index, t)
        if a is not None and b is not None:
            return towers.power(b, a)


@dataclass(frozen=True)
class Reset:
    count: int   # interned hereditary n-polynomial
    seed: int
    mode: str = 'plain'

    def numerical_tail(self):
        if self.mode == "delay":
            return (4,)
        return (0, 2) if self.mode == "probe" else (0,)

    def above_successor(self):
        """Eventually beats F_(omega^2+omega+1), otherwise eventually loses."""
        return self.count != towers.N


def decode(f):
    if f == partial_reset.source(1):
        return Reset(towers.N, towers.N, "probe")
    if f == blc.parse(DELAY):
        return Reset(towers.N, towers.N, "delay")
    if f == blc.parse(OUTER):
        return Reset(towers.N, towers.N, "outer")
    if not (lam(f) and app(f[0])):
        return
    step, term = f[0]
    seed = index(term)
    if seed is None:
        return
    count = towers.ONE
    while app(step):
        factor = index(step[0])
        if factor is None:
            return
        count = towers.mul(count, factor)
        step = step[1]
    if step == partial_reset.STEP and count != towers.ONE:
        return Reset(count, seed)


def compare(f, g):
    a, b = decode(f), decode(g)
    if a is None or b is None:
        return
    if c := towers.compare(a.count, b.count):
        return (c,)*6
    if a.mode == b.mode:
        return (towers.compare(a.seed, b.seed),)*6
    # Compare one of the three exact extensions to a linear clock.
    if "delay" in (a.mode, b.mode):
        p = 1 if a.mode == "delay" else -1
        return (-p, -p, -p, -p, p, p)
    if "probe" in (a.mode, b.mode):
        other = b if a.mode == "probe" else a
        p = 1 if a.mode == "probe" else -1
        if other.seed == towers.N:
            return (p,)*6
        return (-p, -p, p, p, p, p)
    other = b if a.mode == "outer" else a
    p = 1 if a.mode == "outer" else -1
    return (p if other.seed == towers.N else -p,)*6


def signs(left, right):
    result = compare(blc.parse(left), blc.parse(right))
    return "?" if result is None else "".join({-1: "<", 0: "=", 1: ">"}[s] for s in result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", nargs="*")
    args = parser.parse_args()
    programs = args.programs or [CLOCK, SQUARE, SEED, PROBE, DELAY, OUTER, D]
    for b in programs:
        print(b, *(signs(b, c) for c in programs))
