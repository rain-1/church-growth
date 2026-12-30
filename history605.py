"""Exact interpreter on data, suspended histories, and a divergence result.

See 605-history.md. The optional budgets are implementation limits only.
"""
from dataclasses import dataclass


@dataclass(frozen=True)
class Level:
    child: object
    copies: int = 1


@dataclass(frozen=True)
class History:
    index: int
    copies: int = 1


class Limit(Exception):
    pass


class Collision(Exception):
    """Two pending histories met. No beta normal form."""


class Machine:
    def __init__(self, clock, fuel=30000, cap=100000):
        if clock < 1:
            raise ValueError(clock)
        self.clock = clock
        self.fuel = fuel
        self.cap = cap

    def charge(self, cost=1):
        self.fuel -= cost
        if self.fuel < 0:
            raise Limit

    def count(self, k):
        if k > self.cap:
            raise Limit
        return k

    def call(self, a, b):
        self.charge()
        if type(a) is int:
            if type(b) is int:
                if b >= 2 and a >= self.cap.bit_length():
                    raise Limit
                return self.count(b**a)
            p = self.count(a*b.copies)
            if isinstance(b, Level):
                return Level(b.child, p)
            return History(b.index, p)
        if isinstance(a, Level):
            for _ in range(a.copies):
                b = self.call(self.call(a.child, b), a.child)
            return b
        if a.index == 0:
            self.charge(a.copies*self.clock)
            for _ in range(a.copies*self.clock):
                b = Level(b)
            return b
        for _ in range(a.copies):
            if isinstance(b, History):
                if b.index == 0:
                    raise ValueError("unnecessary F operand")
                raise Collision
            b = self.call(History(0), b)
            for i in range(a.index):
                if isinstance(b, History) and b.index == 0:
                    raise ValueError("unexpected F result")
                b = self.call(b, History(i))
        return b

    def answer(self, seed):
        if seed < 1:
            raise ValueError(seed)
        return self.call(History(self.clock), seed)


def odd_prefix(n):
    """Rows used in X_1 M for odd n >= 7, by the table of report 148."""
    if n < 7 or n % 2 == 0:
        raise ValueError(n)
    height = n*n
    for j in range(1, n):
        if height == 0:
            height = j
        elif height >= 7 and height % 2:
            height = 0
        elif height == 2 and j == 3:
            height = 1
        elif height == 1 and j == 4:
            height = 0
        elif height == 5 and j == 6:
            height = 0
        else:
            raise ValueError((n, j, height))
    return height
