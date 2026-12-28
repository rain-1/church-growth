"""Report 395. Exact 49-bit search with one linear argument at the head.

python3 -BO linear49.py ../lambweh
Only nf_flow, normal_size, weight and call_table from Lambweh are required,
with their imports. No database or earlier census counts are consulted.
"""
import sys
from collections import Counter
from pathlib import Path

from flip49 import FLIP, wrapper
from tick_census import Budget, contexts, normal, normalize, tick
from verify_61 import M, app, closed, encode, parse, require, step

TWO = tick(1)
RIGHT = ((app(1, (2, M)),),)
DUP = ((app(1, (app(3, 1, 3),)),),)
SPECIAL = {wrapper(TWO): "Melo", parse(FLIP): "Flip", wrapper(RIGHT): "Right"}


def zero(t):
    return t-1 if type(t) == int else tuple(map(zero, t))


def uses(t, i):
    if type(t) == int:
        return int(t == i)
    return sum(uses(x, i + (len(t) == 1)) for x in t)


def arity(b):
    def lam(t):
        return isinstance(t, tuple) and len(t) == 1
    if not (lam(b) and lam(b[0])):
        return 0
    body = b[0][0]
    h, k = body, 0
    while isinstance(h, tuple) and len(h) == 2:
        h, k = h[0], k+1
    return k if h == 1 and uses(body, 1) == 1 else 0


def classify(t):
    import weight
    import nf_flow
    import normal_size
    import call_table

    try:
        v = normalize(t, 20000)
    except (Budget, RecursionError):
        pass
    else:
        require(closed(v) and normal(v), "ordinary normal form")
        bits = len(encode(v))
        _, other = normal_size.trees(zero(t), witness_bits=bits)
        require(zero(v) == other, "ordinary disagreement")
        return "direct", bits

    if t in SPECIAL:
        return SPECIAL[t], 0
    x = zero(t)
    if weight.prove(encode(t)):
        return "weight", 0
    if nf_flow.find(x, depth=4, budget=10000):
        return "flow", 0

    try:
        size = normal_size.trees(x)
    except (normal_size.Limit, RecursionError):
        pass
    else:
        return "tree", size.bits

    a = t
    for j in range(1, 4):
        if len(a) == 1:
            break
        a = step(a)
        if nf_flow.find(zero(a), depth=4, budget=10000):
            return "after", j

    hit = call_table.search(x, False, 5000)
    if hit and hit["rule"] == "cyclic_calls":
        require(call_table.validate(x, hit), "call table")
        return "cycle", 0
    b = normalize(t[1][0][1][1])
    if b == DUP:
        return "Dup", 0
    return "UNKNOWN", 0


def main(lambweh):
    sys.path.insert(0, str(lambweh.resolve()))
    d, largest = Counter(), Counter()
    seen = set()
    for b in contexts(29, 0, 0):
        k = arity(b)
        if not k:
            continue
        t = wrapper(b)
        word = encode(t)
        require(len(word) == 49 and parse(word) == t and word not in seen, "source")
        seen.add(word)
        name, num = classify(t)
        d[k, name] += 1
        if name in {"direct", "tree"}:
            largest[name] = max(num, largest[name])
        if name not in {"direct", "weight", "flow"}:
            print(name, num, word)
    names = ("direct", "tree", "weight", "flow", "after", "cycle",
             "Right", "Dup", "Flip", "Melo")
    expected = [
        [1872, 4, 178, 316, 1, 2, 1, 2, 0, 0],
        [582, 0, 17, 148, 1, 0, 0, 0, 1, 1],
        [95, 0, 2, 41, 0, 0, 0, 0, 0, 0],
        [5, 0, 0, 7, 0, 0, 0, 0, 0, 0],
    ]
    print("arity", *names)
    for k, row in enumerate(expected, 1):
        actual = [d[k, name] for name in names]
        print(k, *actual)
        require(actual == row, "changed classification")
    require(len(seen) == sum(map(sum, expected)) == 3276, "unclassified")
    require(largest == {"direct": 3625, "tree": 13062566}, "changed maximum")
    print(len(seen), "sources,", dict(largest))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
