"""Stand-alone BLC + application-spine audit for reports 349-350.

Standard library only. Use one-based indices, singleton tuples for
lambdas and pairs for applications. After exposing X_16, a natural j
stands for X_j. No raw-tree evaluator is imported.
"""
from pathlib import Path
import re

BITS = "010001010101010101101010000000000101010101101111011110111011010101010100000011100111010"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def parse(bits):
    stream = iter(bits)

    def read(bound):
        digit = next(stream, None)
        if digit == "0":
            tag = next(stream, None)
            if tag == "0":
                return (read(bound + 1),)
            check(tag == "1", "missing application tag")
            return read(bound), read(bound)
        check(digit == "1", "missing term")
        i = 1
        while True:
            digit = next(stream, None)
            if digit == "0":
                check(i <= bound, "open term")
                return i
            check(digit == "1", "unterminated index")
            i += 1

    t = read(0)
    check(next(stream, None) is None, "trailing bits")
    return t


def app(t, *args):
    for a in args:
        t = t, a
    return t


def iterate(f, n, x):
    for _ in range(n):
        x = f, x
    return x


def church(n):
    return ((iterate(2, n, 1),),)


def cost(t):
    if isinstance(t, int):
        return t + 1
    return 2 + sum(map(cost, t))


def spine(t):
    xs = []
    while isinstance(t, tuple) and len(t) == 2:
        t, x = t
        xs.append(x)
    return t, xs[::-1]


def shift(t, count, bound=0):
    if isinstance(t, int):
        return t if t <= bound else t + count
    return tuple(shift(a, count, bound + (len(t) == 1)) for a in t)


def subst(t, arg, index=1):
    if isinstance(t, int):
        if t == index:
            return shift(arg, index - 1)
        return t - (t > index)
    return tuple(subst(a, arg, index + (len(t) == 1)) for a in t)


def normal(t):
    h, xs = spine(t)
    while xs and isinstance(h, tuple):
        h, xs = spine(app(subst(h[0], xs[0]), *xs[1:]))
    if isinstance(h, tuple):
        return (normal(h[0]),)
    return app(h, *map(normal, xs))


def expose(bits=BITS):
    t = parse(bits)
    check(len(bits) == cost(t) == 87, "wrong cost")
    check(len(t) == 2, "wrong outer application")
    outer, m = t
    check(m == church(2) and len(outer) == 1, "wrong input or binder")
    f, args = spine(subst(outer[0], m))
    check(len(args) == 7 and args[-4:] == [m]*4, "wrong suffix")
    check(f == m and args[:2] == [m, m], "wrong clock")
    check(normal(app(f, *args[:2])) == church(16), "wrong height")
    H = args[2]
    check(H == ((((app(1, 4, 4, 3, 2, 1),),),),), "wrong operator")
    check(normal(app(H, 4, 3, 2, 1)) == app(1, 4, 4, 3, 2, 1), "wrong H")
    check(normal(app(H, m, 2, 1, m)) == app(iterate(2, 16, 1), m),
          "incorrect rigid fan test")
    return app(16, 0, 0, 0)


def projects(source, target):
    """Match using the right operand spine, from outermost operator in."""
    if source == target:
        return True
    while isinstance(source, tuple):
        left, source = source
        if isinstance(target, tuple) and projects(left, target[0]):
            target = target[1]
    return isinstance(target, int) and source >= target


def expand(t):
    head, xs = spine(t)
    check(len(xs) >= 3, "missing head arguments")
    a, b, y, *rest = xs
    if head == 0:
        return app(a, (a, b), y, *rest)
    return app(y, head-1, head-1, a, b, y, *rest)


def fan(t, count):
    head, xs = spine(t)
    check(head > 0 and len(xs) >= 3, "fan unavailable")
    # nu(Y) >= 4 at base two. This verifier never needs a larger budget.
    check(1 <= count <= 16, "excessive repetitions")
    return app(iterate(xs[0], count, xs[1]), *xs[2:])


def trim(t, target):
    check(projects(t, target), "invalid pruning")
    return target


def launch(bits=BITS, items=15, zeros=0, label=13, entry=1, tail=0):
    check(items >= 1 and zeros >= 0 and 2 <= label <= 13, "invalid target")
    check(entry >= 1 and tail >= 0, "invalid header")
    t = expose(bits)
    t = trim(expand(t), app(15, 15, 0, 0, 0))
    t = trim(expand(t), app(14, 14, 15, 0, 0, 0))
    t = expand(t)
    check(spine(t)[0] == 0, "missing zero")
    t = expand(expand(t))
    check(t == app(15, 12, 12, (13, 13), 14, 15, 0, 0, 0), "wrong focus")
    u = 1, 1
    r = 1, iterate(u, entry, (label, 1))
    power = 1, iterate(u, entry, 1)
    a = 1, iterate(power, tail, (r, 1))
    t = trim(fan(t, 4), app(1, u, (13, 13), 14, 15, 0, 0, 0))
    t = trim(fan(t, entry + 2), app(1, r, 14, 15, 0, 0, 0))
    t = trim(fan(t, tail + 3), app(1, a, 15, 0, 0, 0))
    code = 1, iterate(a, items, 1)
    return trim(fan(t, items + zeros + 1), app(iterate(0, zeros, code), 0, 0, 0))


if __name__ == "__main__":
    report = Path(__file__).parent / "reports" / "349-closed.md"
    literal, = re.findall(r"^[01]{80,}$", report.read_text(), re.M)
    check(literal == BITS, "published input changed")
    for copies, zeros in [(1, 2), (15, 0)]:
        launch(literal, copies, zeros)
        print(f"87 bits, height 16, {copies} level-11 items, {zeros} appended zeros")
    launch(literal, entry=14, tail=13)
    print("15 items with entry 14 and 13 powers of omega^14 each")
