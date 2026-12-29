"""Reports 439–440. Find and replay finite schedules for the reset rule.

Small grids only. Church/ForestReset.lean handles the quantifiers and m=24.
Neither program classifies wrapper 136 itself.
"""
from functools import cache
from itertools import product
from typing import NamedTuple

from ladder49 import source
from remaining49 import block, n, reverse_check, tail
from segment49 import apply, box
from verify_61 import require


class Shape(NamedTuple):
    offset: int = 3
    drop: int = 4


class Forest:
    """Hash-cons by small integer children. Nil has ID zero."""

    def __init__(self):
        self.nodes = [None]
        self.ids = {}
        self.le = cache(self._le)

    def cons(self, x, xs):
        key = x, xs
        if key not in self.ids:
            self.ids[key] = len(self.nodes)
            self.nodes.append(key)
        return self.ids[key]

    def _le(self, s, t):
        if not t or s == t:
            return True
        if not s:
            return False
        x, a = self.nodes[s]
        y, b_ = self.nodes[t]
        return self.le(y, x) and self.le(a, b_)

    def alt(self, length, t):
        xs = 0
        for i in reversed(range(length)):
            xs = self.cons(0 if i%2 else t, xs)
        return xs


def replay(k, shape=Shape(), extra=0):
    """Check all positive intermediate judgments through i=2k+3+extra.

    The integer k is the abstract batch size. Only k=2**m for even
    m>=4 is used in the semantic interpretation of these checks.
    """
    require(type(k) is int and 1 <= k <= 128, "small grid")
    require(type(extra) is int and 0 <= extra <= 5, "extra levels")
    offset, drop = shape
    require(type(offset) is int and offset >= 0, "offset")
    require(type(drop) is int and drop > 0, "decreasing tree")
    f = Forest()
    length = 2*k

    @cache
    def tree(a, b_):
        if not a:
            return 0
        return f.alt(a, tree(b_, max(0, a-drop)))

    def start(i):
        return tree(max(0, i-offset), length)

    domain = prev = 0
    for i in range(1, length+4+extra):
        # The previous batch is called at its actual input (O, start(i-1)).
        r = start(i-1)
        if i == 1:
            require(r == 0, "first")
        else:
            domain = f.cons(prev, domain)
        result = start(i)
        for j in range(1, k+1):
            result = f.cons(r, f.cons(0, result))
            require(f.le(result, domain), f"nonrepeatable at {i=} {j=}")
        prev = f.alt(length, r)
        require(f.le(result, prev), "weakening")
    return k*(length+3+extra)


def discover(grids):
    for shape in map(Shape._make, product(range(8), range(1, 9))):
        try:
            for k in grids:
                replay(k, shape)
        except ValueError:
            continue
        yield shape


def nested(m, depth):
    """Check the odd split including the new guard for small parameters.

    Each round takes v to guard(v), not to A(v).

    Keep the final rigid heads separate. Each rigid must still normalize
    its operand, even when the shape of the next word forgets its payload.
    """
    require(m in (4, 6, 8) and depth in (1, 2, 3), "nested grid")
    k = 2**m
    p = block(m)
    v = n
    for _ in range(depth):
        y = tail(m, v)
        a = apply("baa", p, v) + box(n+p, m-1)*2
        for _ in range(m-1):
            a = apply("baa", a, n)
            require(a[:1] == n, "rigid")
            a = a[1:]
        require(a == (n+p)*k + box(y, 2)*(k//2), "split")
        guard = apply("baa", a[k*len(n+p):], n)
        require(guard == n + box(y)*k, "guard")
        require(apply("baa", p, guard) == box(tail(m, guard), m+1), "guarded p")
        # Act on C y' exactly as in the proof, with a formal neutral y'.
        require(apply("baa", guard[1:], box(n, m)) == box(n, m)+y*(2*k),
                "guard operand")
        v = guard


if __name__ == "__main__":
    source()
    reverse_check()
    survivors = list(discover((2, 4, 8)))
    print("sample survivors", survivors)
    for k in (16, 64):
        print("batch", k, "checks", replay(k))
    for m in (4, 6, 8):
        nested(m, 3)
        print("guarded steps checked", m, 3)
