"""Closed binary lambda calculus. int = zero-based index, (body,) = lambda,
(f, a) = application. Evaluation is weak head call-by-name."""

from functools import cache
from typing import NamedTuple


def parse(bits):
    def read(i, k):
        if bits[i] == "1":
            j = bits.index("0", i)
            if j - i > k:
                raise ValueError("free variable")
            return j - i - 1, j + 1
        left, pos = read(i + 2, k + (bits[i + 1] == "0"))
        if bits[i + 1] == "0":
            return (left,), pos
        y, j_end = read(pos, k)
        return (left, y), j_end

    if set(bits) - set("01"):
        raise ValueError("non-binary digit")
    try:
        term, end = read(0, 0)
    except IndexError:
        raise ValueError("truncated term") from None
    if end != len(bits):
        raise ValueError("trailing bits")
    return term


def encode(t):
    if isinstance(t, int):
        return "1" * (t + 1) + "0"
    return ("00" if len(t) == 1 else "01") + "".join(map(encode, t))


def subst(t, arg, index=0):
    # At a closed head redex arg is closed, so lifting it is unnecessary.
    if isinstance(t, int):
        return arg if t == index else t - (t > index)
    if len(t) == 1:
        return (subst(t[0], arg, index + 1),)
    return subst(t[0], arg, index), subst(t[1], arg, index)


class Result(NamedTuple):
    status: str
    steps: int
    start: int = -1
    growth: int = 0


def run(t, limit=128, nodes=20000):
    stack = []
    seen = {}
    try:
        for step in range(limit + 1):
            while len(t) == 2:
                stack.append(t[1])
                t = t[0]
            if not stack:
                return Result("halt", step)
            if step >= 4:
                pending = [t, *stack]
                for _ in range(nodes):
                    if not pending:
                        break
                    x = pending.pop()
                    if type(x) is tuple:
                        pending.extend(x)
                if pending:
                    return Result("size", step)
            args = tuple(reversed(stack))
            for old, start in seen.get(t, ()):
                if args[: len(old)] == old:
                    growth = len(args) - len(old)
                    return Result("pump" if growth else "loop", step, start, growth)
            seen.setdefault(t, []).append((args, step))
            if step == limit:
                return Result("limit", step)
            t = subst(t[0], stack.pop())
    except RecursionError:
        return Result("recursion", step)


def generate(mode, n, k=0):
    if mode == "depth":
        yield from range(k)
        if n == 0:
            return
        sub = n - 1
        pairs = [(sub, sub)]
    else:
        if n < 2:
            return
        if n <= k + 1:
            yield n - 2
        sub = n - 2
        pairs = ((i, sub - i) for i in range(2, sub - 1))
    for x in small(mode, sub, k + 1):
        yield (x,)
    for a, b in pairs:
        for x in small(mode, a, k):
            for y in small(mode, b, k):
                yield x, y


@cache
def small(mode, n, k):
    return tuple(generate(mode, n, k))


@cache
def count(mode, n, k=0):
    if mode == "depth":
        return (
            k if n == 0 else k + count(mode, n - 1, k + 1) + count(mode, n - 1, k) ** 2
        )
    if n < 2:
        return 0
    return (
        int(n <= k + 1)
        + count(mode, n - 2, k + 1)
        + sum(count(mode, i, k) * count(mode, n - 2 - i, k) for i in range(2, n - 3))
    )
