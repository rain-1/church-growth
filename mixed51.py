"""Report 468. Exact result kinds and bounded numerical replay for mixed trees."""
from collections import Counter
from dataclasses import dataclass
from itertools import product

from ascent53 import numeral
from tick_census import Budget, normalize
from verify_61 import app, closed, encode, require, trees


@dataclass(frozen=True)
class Value:
    # Empty prefix means C_count. Otherwise the value is H^count or (H arg)^count.
    prefix: tuple = ()
    arg: object = None
    count: int = 1

    def __post_init__(self):
        if self.count < 1 or any(n < 1 for n in self.prefix):
            raise ValueError("positive indices required")
        if not self.prefix and self.arg is not None:
            raise ValueError("a numeral has no payload")

    def kind(self):
        if not self.prefix:
            return "Z"
        return "X" if self.arg is None or self.arg.kind() == "X" else "Y"

    def bits(self):
        if not self.prefix:
            return 5*self.count + 6
        extra = sum(5*k+8 for k in self.prefix)
        if self.arg is None:
            return 4 + (11+extra)*self.count
        overhead = 4+extra+self.arg.bits()
        return 2+(2+overhead)*2**self.count-overhead


def number(n):
    return Value(count=n)


def join(left, right):
    return "Y" if (left, right) == ("X", "Z") else right


def kind(t):
    return t.kind() if isinstance(t, Value) else join(kind(t[0]), kind(t[1]))


def rightmost(t):
    while not isinstance(t, Value):
        t = t[1]
    return t.kind()


def spine(t):
    if rightmost(t) == "X":
        return "X"
    while not isinstance(t, Value):
        if rightmost(t[0]) == "X":
            return "Y"
        t = t[1]
    return "Z"


def source(t):
    if not isinstance(t, Value):
        return source(t[0]), source(t[1])
    if not t.prefix:
        return numeral(t.count)
    require(t.count == 1 and t.arg is None, "source atoms")
    return ((app(1, *map(numeral, t.prefix), 2, 1),),)


def evaluate(t, limit=128, fuel=5000):
    """Stop when counts exceed the cap, leaving kind(t) exact for every tree."""
    def power(base, n):
        if base.prefix:
            count = base.count*n
        else:
            count = base.count**n
        if count > limit:
            raise Budget
        return Value(base.prefix, base.arg, count)

    def call(op, arg):
        nonlocal fuel
        fuel -= 1
        if fuel < 0 or op.count > limit or arg.count > limit:
            raise Budget
        if not op.prefix:
            return power(arg, op.count)
        if op.count > 1:
            unit = Value(op.prefix, op.arg)
            for _ in range(op.count):
                arg = call(unit, arg)
            return arg
        if op.arg is None:
            return Value(op.prefix, arg)
        # (H U)V -> V C1 ... Ck U V.
        u = arg
        for n in op.prefix:
            u = call(u, number(n))
        return call(call(u, op.arg), arg)

    def go(t):
        if isinstance(t, Value):
            return t
        return call(go(t[0]), go(t[1]))

    return go(t)


def check():
    atoms = (number(1), number(2), Value((1,)), Value((2,)), Value((1, 2)))
    totals = Counter()
    verified = Counter()
    for n in range(1, 5):
        for seq in product(atoms, repeat=n):
            for t in trees(seq):
                tag = kind(t)
                require(tag == spine(t), "right spine")
                totals[tag] += 1
                try:
                    v = evaluate(t)
                except (Budget, RecursionError):
                    continue
                require(v.kind() == tag, "computed kind")
                size = v.bits()
                if size > 6000:
                    continue
                try:
                    u = normalize(source(t), fuel=50000)
                    actual = len(encode(u))
                except (Budget, RecursionError):
                    continue
                require(actual == size and closed(u), "size")
                if tag == "Z":
                    require(u == numeral(v.count), "numeral")
                verified[tag] += 1
    print("All", dict(totals))
    print("Direct readout", dict(verified))
    require(sum(totals.values()) == 3405 and min(verified.values()) > 10, "coverage")


if __name__ == "__main__":
    check()
