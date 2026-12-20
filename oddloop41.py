"""Evaluate feedback through reversal towers at input three. Note 147."""

from dataclasses import dataclass

from arithmetic import K, R
from balance41 import split
from symbolic import app, lam

LIMIT = 128


class Outside(Exception):
    pass


@dataclass(frozen=True)
class Height:
    value: int
    exact: bool = True

    def down(self):
        if self.value <= 1 and not self.exact:
            raise Outside
        return Height(self.value - 1, self.exact)


def number(index):
    return ("N", index)


def stack(h, powered):
    if h.value == 0:
        return number(Height(27, False))
    return ("P" if powered else "X", h)


def scale(a, b):
    v = a.value * b.value
    return Height(min(LIMIT, v), a.exact and b.exact and v <= LIMIT)


def action(x, y, diagonal=False):
    a, i = x
    b, j = y
    if a == "K":
        return ("k", y)
    if a == "k":
        return i
    if a == "N":
        if b == "N":
            if i.value <= 5 and j.value <= 5:
                v = j.value**i.value
                return number(Height(min(LIMIT, v), v <= LIMIT and i.exact and j.exact))
            return number(Height(LIMIT, False))
        if b == "R":
            return ("R", scale(i, j))
        if b in ("P", "X"):
            return stack(j, True)
    if a == "R" and b == "N":
        return stack(i, False)
    if a in ("X", "P"):
        if diagonal:
            return number(Height(27, False))
        if b == "N":
            return stack(i.down(), True)
        if b == "R" and j == Height(1):
            if a == "X":
                return x
            return stack(i.down(), True)
    raise Outside


def evaluate(t, env):
    if type(t) == int:
        return env[t]
    if t == K:
        return ("K", None)
    if t == R:
        return ("R", Height(1))
    if app(t):
        a, b = t
        return action(evaluate(a, env), evaluate(b, env), a == b)
    raise Outside


def run(shape, trace=None):
    (counts, y, seed), args = shape
    env = (number(Height(3)),)
    h = Height(1)
    for count in counts:
        h = scale(h, evaluate(count, env)[1])
    if not h.exact:
        raise Outside
    x = evaluate(seed, env)
    for _ in range(h.value):
        x = evaluate(y, (x, *env))
        if trace is not None:
            trace.append(x)
    for t in args:
        x = action(x, evaluate(t, env))
    return x


def reject(g):
    if lam(g):
        for shape in split(g[0]):
            try:
                if run(shape)[0] in ("X", "P"):
                    return True
            except Outside:
                pass
    return False
