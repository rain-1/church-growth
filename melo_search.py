"""Explore the two fixed ticks through 60 bits. Run python3 -BO melo_search.py.

The bounded screen is a candidate generator. The independent literal checks
replay only finite prefixes, leaving unbounded iterations to report 386.
"""
from collections import Counter

from verify_61 import M, app, closed, encode, parse, require, step, trees


T = ((app(1, 2, M),),)
T3 = (((app(1, 3, 2, M),),),)
U = (app(1, (1, T)),)
L = (app(1, T, 1),)
V3 = (app(1, (1, 1)),)
V4 = (app(1, (1, (1, 1))),)
H = (T, T)
Z = app(U, U, U)

# (name, BLC, source, beta steps, leading M count, remaining arguments)
WITNESSES = [
    ("Melo", "0100011010000110011000000101101100000011100111010",
     ((app(1, 1),), U), 29, 6, [H, M]),
    ("Tree", "01000101101010000110011000000101101100000011100111010",
     ((app(1, 1, 1),), U), 29, 6, [H, M, U]),
    ("Power", "010001011010011010000110011000000101101100000011100111010",
     ((app((1, 1), (1, 1)),), U), 29, 6, [H, M, (U, U)]),
    ("Right3", "01000110011000000101101100000011100111010000110011010",
     (U, V3), 27, 7, [H, M]),
    ("Diagonal", "010001010110101010000101100000010110110000001110011101010",
     ((app(1, 1, 1, 1),), L), 92, 33, [L, L]),
    ("Right4", "010001100110000001011011000000111001110100001100110011010",
     (U, V4), 34, 9, [(T, H), M, (T, H), M]),
    ("Delay", "010001010110101000110000110011000000101101100000011100111010",
     ((app(1, 1, 1, (2,)),), U), 29, 6, [H, M, U, (U,)]),
    ("Left", "010001010110101010000110011000000101101100000011100111010",
     ((app(1, 1, 1, 1),), U), 29, 6, [H, M, U, U]),
    ("Double", "010001100101101010000110011000000101101100000011100111010",
     ((app(1, app(1, 1, 1)),), U), 30, 6, [H, M, U, (Z, T)]),
]


def instantiate(t, tick):
    if t == "T":
        return tick
    if isinstance(t, int):
        return t
    return tuple(instantiate(child, tick) for child in t)


def templates(tick):
    # One binder around a tree with the tick as its argument.
    n = len(encode(tick))
    for k in range(1, (60 - n - 2) // 4 + 1):
        for body in trees([1] * k):
            yield (body,), "T"
    # Two binders. Try both orientations and every split into two nonempty
    # sets of variable leaves. Add a vacuous binder around one variable to
    # test delays (costs three bits, with 1 becoming 2 under the binder).
    for k in range(2, (60 - n - 4) // 4 + 1):
        choices = [None]
        if n + 4 + 4*k + 3 <= 60:
            choices.extend(range(k))
        for delay in choices:
            leaves = [(2,) if i == delay else 1 for i in range(k)]
            for p in range(1, k):
                for i in range(p + 1):
                    for body in trees(leaves[:i] + ["T"] + leaves[i:p]):
                        for other in trees(leaves[p:]):
                            yield (body,), (other,)
                            yield (other,), (body,)


def replace(t, x):
    # The argument is closed. Retain the sharing in vacuous delayed bodies.
    cache = {}

    def visit(a, depth):
        if isinstance(a, int):
            return x if a == depth else a
        if isinstance(a, str):
            return a
        key = id(a), depth
        if key not in cache:
            cache[key] = tuple(visit(b, depth + (len(a) == 1)) for b in a)
        return cache[key]

    return visit(t, 1)


def probe(t, arity):
    # Contract whole tick and numeral redexes. A hit is an opening, never
    # a verdict. Emit the suffix in application order.
    stack = []
    for _ in range(100):
        while isinstance(t, tuple) and len(t) == 2:
            stack.append(t[1])
            t = t[0]
            if len(stack) > 70:
                return
        if isinstance(t, tuple) and stack:
            t = replace(t[0], stack.pop())
        elif t == "T" and len(stack) >= arity:
            args = [stack.pop() for _ in range(arity)]
            t = app(args[-1], *args[:-1], "M")
        elif t == "M" and len(stack) >= 2:
            i = 0
            while i < len(stack) and stack[-1-i] == "M":
                i += 1
            if i >= 2:
                return i + 1, list(reversed(stack[:-i]))
            f, y = stack.pop(), stack.pop()
            t = app(f, (f, y))
        else:
            return


def discover():
    screened = {}
    counts = Counter()
    hits = Counter()
    exact = []
    for tick, arity in [(T, 2), (T3, 3)]:
        for t in templates(tick):
            src = instantiate(t, tick)
            bits = encode(src)
            require(len(bits) <= 60 and closed(src), "grammar")
            require(bits not in screened, "duplicate")
            key = arity, len(bits)
            counts[key] += 1
            opening = probe(t, arity)
            screened[bits] = opening
            if opening:
                hits[key] += 1
                k, args = opening
                if arity == 2 and args == [("T", "T"), "M"]:
                    exact.append((len(bits), k, bits))
    for key in sorted(counts):
        print("arity, bits", *key, "screened", counts[key], "hits", hits[key])
    print("total", len(screened), "hits", sum(hits.values()))
    for item in sorted(exact):
        print("Melo suffix: bits, height, source", *item)
    return screened


def check():
    screened = discover()
    for name, bits, source, steps, count, tail in WITNESSES:
        require(screened[bits] is not None, "undetected " + name)
        t = parse(bits)
        require(t == source and encode(t) == bits, "source " + name)
        for _ in range(steps):
            t = step(t)
        require(t == app(M, *([M] * (count-1) + tail)), "prefix " + name)
        print(name, len(bits), "bits", steps, "literal head steps")
    tree, w = 1, T
    for i in range(10):
        require(len(encode((tree,))) == 35*2**i - 31, "tree readout")
        require(len(encode(w)) == 29 + 24*i, "W readout")
        tree, w = app(tree, (tree, T)), (app(1, w, M),)


if __name__ == "__main__":
    check()
