"""Orbit decisions for 13772261. Report 648.

The concrete evaluator is an algorithm in principle. Its default budget is
only for inspecting short prefixes. A budget exit is never a certificate.
"""

from dataclasses import dataclass, replace
import blc
from blocks_bound import named
from ranges import program

SOURCE = named(r"\m.m (\x.x x) (\a\b.b (b m a))")


@dataclass(frozen=True)
class N:
    index: int


@dataclass(frozen=True)
class W:
    h: int
    count: int = 1


@dataclass(frozen=True)
class X:
    parent: object
    count: int = 1


@dataclass(frozen=True)
class Marked(Exception):
    height: int
    count: int
    level: int


class Budget(Exception):
    """No conclusion, even about the current internal orbit."""


class Collision(Exception):
    """Only conclusive inside the designated ancestral calls."""


class Restart(Exception):
    """Additional whole-source exit. The current ancestor need not recur."""


class Machine:
    def __init__(self, n, steps=5000, bits=4096):
        assert n >= 3
        self.n = n
        self.m = N(n)
        self.steps = steps
        self.bits = bits
        self.w = self.exp(n, n + 1)

    def spend(self, k=1):
        if self.steps is not None:
            self.steps -= k
            if self.steps < 0:
                raise Budget("steps")

    def exp(self, b, e):
        if self.bits is not None and (b.bit_length() - 1) * e >= self.bits:
            raise Budget("exponent")
        return b**e

    def power(self, x, p):
        if isinstance(x, N):
            return N(self.exp(x.index, p))
        return replace(x, count=x.count * p)

    def build(self, p, y):
        if isinstance(y, W):
            if y.count == 1:
                return W(y.h + p)
            raise Marked(p, y.count, y.h)
        assert isinstance(y, (N, X))
        self.spend(p)
        for _ in range(p):
            y = X(y)
        return y

    def app(self, x, y):
        self.spend()
        if isinstance(x, N):
            return self.power(y, x.index)
        if isinstance(x, W) and x.h == 0:
            return self.build(x.count, y)
        if x.count != 1:
            op = replace(x, count=1)
            for _ in range(x.count):
                y = self.app(op, y)
            return y
        if isinstance(x, W):
            if isinstance(y, W) and y.count == 1 and (y.h in (1, x.h) or y.h >= self.w):
                raise Collision(x.h, y.h)
            assert 0 < x.h <= self.w
            a = W(x.h - 1)
        else:
            assert isinstance(x, X)
            a = x.parent
        if isinstance(y, N):
            s = y.index
            return self.power(a, s * self.exp(self.n, s))
        return self.app(y, self.app(self.app(y, self.m), a))

    def source(self):
        """Whole source, allowing a separate undecided restart."""
        stage = 2
        try:
            # U U = U W_w = W_w (W_(w-1)^[w] G).
            y = self.app(W(self.w), self.app(W(self.w - 1, self.w), W(0)))
            for stage in range(3, self.n + 1):
                y = self.app(y, y)
            return y
        except RecursionError as exc:
            raise Budget("recursion") from exc
        except Collision as loop:
            i, j = loop.args
            if stage == 2 and (i == j or (i, j) == (1, self.w)):
                return loop
            return Restart(stage, i, j)
        except Marked as mark:
            return mark

    def orbit(self, level, k):
        """Return step and representative, collision, or first mark.\n\n        Above level three a mark can occur inside an unfinished call.\n"""
        assert 1 <= level <= (self.w - 3) // 2 and 0 <= k <= self.w
        y = self.m
        for i in range(1, k + 1):
            try:
                y = self.app(W(level), y)
            except RecursionError as exc:
                raise Budget("recursion") from exc
            except Collision as loop:
                return i, loop
            except Marked as mark:
                assert level >= 3
                if level == 3:
                    assert i >= 3 and mark.level == 1 and mark.height >= self.w
                return i, mark
        return k, y


def certificate():
    """Composition of the outer rows. The primitive rows are proved in 648."""
    # n fresh numeral, p ordinary power, t tall bare tower, l any bare
    # positive ordinary tower, g constructor power, u/v powers of W1/W2,
    # ! an ancestral collision. Input M has the same numerical row.
    D0 = set("np")
    D = D0 | set("tl")
    E = set("nptg!")
    A = E | {"u"}
    U = {"n": {"g"}, "p": D0, "t": D0, "l": D0 | {"t"}, "g": {"t"}, "!": {"!"}}
    B = {"n": {"u"}, "p": D0, "t": D0, "l": E, "g": {"t"}, "!": {"!"}}
    C = {"n": {"v"}, "p": D0 | {"!"}, "t": D0 | {"!"}, "g": {"t", "*"}, "!": {"!"}}
    # '*' is the marked exit. z stands for W_h with h >= w.
    U["z"] = B["z"] = {"!"}

    def images(row, states):
        return set().union(*(row[x] for x in states))

    def stack(row, start):
        # Bound after at least two calls, then demand closure.
        states = images(row, images(row, start))
        while True:
            new = states | images(row, states)
            if new == states:
                return states
            states = new

    on_g = {"n": {"g"}, "p": D, "t": D, "g": {"z"}, "u": E, "!": {"!"}}
    on_u = {"n": {"u"}, "p": D, "t": D, "g": {"z"}, "u": {"!"}, "!": {"!"}}
    on_v = {
        "n": {"v"},
        "p": D0 | {"!"},
        "t": D0 | {"u", "!"},
        "g": {"z"},
        "u": E,
        "!": {"!"},
    }
    assert stack(U, {"n"}) <= E
    U["u"] = stack(U, images(on_g, E))
    B["u"] = stack(U, images(on_u, E))
    assert U["u"] <= E and B["u"] <= E
    assert stack(B, {"n"}) <= A
    U["v"] = stack(B, images(on_g, A))
    B["v"] = stack(B, images(on_u, A))
    assert U["v"] <= A and B["v"] <= A
    C["u"] = stack(U, images(on_v, E))
    C["v"] = stack(B, images(on_v, A))
    assert C["u"] <= E and C["v"] <= A
    assert images(C, A | {"v"}) <= A | {"v", "*"}
    assert "*" not in images(C, (A | {"v"}) - {"g"})
    return U, B, C


def check():
    assert blc.encode(SOURCE) == program(37, 13772261)
    rows = certificate()
    print("13772261: W2 and W3^3 decisions. W3 marked exit only on [G]_p.")
    return rows


if __name__ == "__main__":
    check()
