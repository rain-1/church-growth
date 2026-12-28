"""Checked base-two compiler moves for reports 349 and 350."""
from collections import Counter

import blc
import hydra_klammer as h
import hydra_stack as hs
import klammer as k
from atlas import numeral
from epsilon import term
from test_epsilon import nf

SOURCE = r"(\m.m m m (\g\a\b\y.y g g a b y) m m m m) (\f\x.f(f x))"


class Two(h.Compiler):
    """Replace ordinary internal repetitions with four-copy positive fans."""

    def __init__(self, tree, x):
        if x < 2:
            raise ValueError("need x >= 2")
        self.n, self.x, self.tree, self.counts = 2, x, tree, Counter()

    def repeat(self, d):
        self.fan(d, 4)


def index(items=15, label=13, entry=1, tail=0):
    """The selected sum of items at level label-2, before any outer M."""
    a = k.ONE * entry
    b = k.symbol(0, tail=a) * tail
    return k.symbol(label - 2, ((k.ONE, a),), b) * items


def launch(items=15, zeros=0, label=13, entry=1, tail=0):
    """Leave a spare and a disposable after each inner fan."""
    if not (1 <= entry <= 14 and 0 <= tail <= 13):
        raise ValueError("outside inner fan budget")
    if not (1 <= items and 0 <= zeros and items + zeros <= 15 and 2 <= label <= 13):
        raise ValueError("outside launch budget")
    p = Two(hs.initial(16, 3), 4)
    for i in range(3):
        p.raw(3 + i, 16 - i)
        if i < 2:
            p.trim(4 + i, hs.leaf(15 - i))
    p.raw(7, 0)  # genuine two-copy beta step
    p.raw(6, 13)
    p.repeat(8)
    p.trim(6, h.append(h.UNIT.raw, h.S))
    p.fan(7, entry + 2)
    code = h.encode(index(items, label, entry, tail))
    atom = code.items[0]
    p.trim(5, h.append(atom.headers[0].raw, h.S))
    p.fan(6, tail + 3)
    p.trim(4, h.append(atom.raw, h.S))
    p.fan(5, items + zeros + 1)
    p.trim(3, h.append(code.raw, *((h.M,) * zeros)))
    return p


def main():
    t = term(SOURCE)
    s = blc.encode(t)
    print(len(s), s)
    if blc.parse(s) != t or len(s) != 87:
        raise ValueError("wrong encoding")
    if nf(((numeral(2), numeral(2)), numeral(2))) != numeral(16):
        raise ValueError("wrong height")
    for copies, zeros in [(1, 2), (15, 0)]:
        print(copies, zeros, launch(copies, zeros).counts)
    print("full headers", launch(entry=14, tail=13).counts)
    for i in (0, 1, 2, 11):
        for x in (2, 3, 4):
            z = h.encode(k.landmark(i))
            for _ in range(3):
                p = Two(hs.apply(z.raw, h.M), x)
                z = p.project(z)
    print("36 projected steps passed")


if __name__ == "__main__":
    main()
