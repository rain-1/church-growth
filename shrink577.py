"""Report 577. Search for generators with a protected suffix of arguments.

Run python3 -B shrink577.py. The census inspects syntax only. The finite
dictionary checks reduce with a fresh variable and have no search cutoff.
"""
from functools import cache
from importlib import import_module
from itertools import product

import blc
from fold557 import COPY, ERASE, OPERAND, SCOPE, normal, shell

lc = import_module("paper.93.check")


@cache
def protects(t, r, arbitrary=0):
    """Sufficient condition for shielding r trailing arguments.

    t is beta-normal de Bruijn syntax. Bits in 'arbitrary' mark variables
    whose substitutions have no guarantee. Other free indices denote
    protected terms. Supplied arguments are safe before the final suffix.
    """
    if isinstance(t, int):
        return not (arbitrary & (1 << t))
    if len(t) == 2:
        return all(protects(child, r, arbitrary) for child in t)
    binders = 0
    while isinstance(t, tuple) and len(t) == 1:
        binders += 1
        t = t[0]
    reverse_args = []
    while not isinstance(t, int):
        if len(t) != 2:
            raise ValueError("expected a beta-normal term")
        t, arg = t
        reverse_args.append(arg)
    # Of the arguments consumed by the binder block, j came from the
    # trailing suffix. Refill at most those j slots with arbitrary terms.
    for j in range(min(r, binders) + 1):
        mask = (arbitrary << binders) | ((1 << j) - 1)
        if mask & (1 << t):
            return False
        if not all(protects(a, r, mask) for a in reverse_args[j:]):
            return False
    return True


def example(y, d, length, words):
    # 0 wraps x in d. 1 appends y. The selector obstruction works in
    # either orientation.
    push = (0, y)
    source = shell(blc.encode(d), blc.encode(push))
    assert len(source) == length
    assert blc.encode(blc.parse(source)) == source
    assert protects(y, 2)
    x = "x"
    for word, goal in words.items():
        value = x
        for bit in word:
            value = lc.subst(d if bit == "0" else push, value)
        assert lc.nf(value) == goal, word
    print(length, source)


def examples():
    lam, app = lc.lam, lc.app
    assert protects(lc.K, 1) and not protects(lc.K, 2)
    assert not protects(lc.I, 1)
    assert not protects(lc.S, 2)
    # De Bruijn 1 under the extra lambda denotes the previous index 0.
    y = lam(3, app(2, app(1, (1,), 0)))
    z = lam(3, app(2, (2,), (1, 0)))
    application = lam(2, app("x", (1, 0)))
    example(y, lam(1, (0, 1)), 84, {
        "1": ("x", y), "01011": application,
        "0011": lc.I, "0010111011": lc.K,
    })
    example(z, lam(1, (0, (2,))), 88, {
        "1": ("x", z), "01": application, "001010110111": lc.K,
    })


def matches(t, goal):
    """Compare with a normal target, stopping at the first forced mismatch."""
    t = lc.head(t)
    if not isinstance(t, tuple):
        return t == goal
    return (isinstance(goal, tuple) and len(t) == len(goal)
            and all(matches(a, b) for a, b in zip(t, goal)))


def short_words(generators):
    goal = lc.lam(2, lc.app("x", (1, 0)))
    for y in generators:
        for size in range(6):
            for word in product("01", repeat=size):
                t = "x"
                for bit in word:
                    t = (lc.app(0, t),) if bit == "0" else (t, y)
                if matches(t, goal):
                    yield blc.encode(y), "".join(word)


def census():
    counts = []
    hits = []
    for cost in range(25, 32):
        # The free placeholder of normal() may not occur in a closed generator.
        generators = [blc.parse(p.bits) for p in normal(cost)
                      if not p.used and p.flags == ERASE | COPY | OPERAND | SCOPE]
        if cost <= 26:
            hits.extend(short_words(generators))
        row = [len(generators)]
        row.extend(sum(protects(t, r) for t in generators) for r in (1, 2))
        print(cost, *row)
        counts.append(row)
    totals = [sum(column) for column in zip(*counts)]
    print("total", *totals)
    assert totals == [11596, 2783, 1261]
    print("Application words through 5 digits in shells through 84 bits", hits)
    assert hits == [("00000001111001011100011010", "01011")]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    examples()
    census()
