"""Reproduce the exact 53-bit extension of the literal-kernel search in report 389.

Write the sources missed by the OLD pass to stdout, including the new winner
over the selected 55-bit target. A miss never certifies divergence.
"""
from collections import Counter
import sys

from ascent53 import BITS
from tick_census import (Budget, classify, contexts, fill, identify, normalize, tick)
from verify_61 import closed, encode, parse, require


def sources():
    for r in range(1, 8):  # tick(r) costs 25 + 4r bits
        op = tick(r)
        for ctx in contexts(53 - len(encode(op)), 0, 1):
            yield r, fill(ctx, op)


def check_size(t):
    # A returned tree can be too deep for a second recursive traversal.
    todo = [(t, 0)]
    bits = 0
    while todo:
        node, depth = todo.pop()
        if isinstance(node, int):
            require(1 <= node <= depth, "loose index")
            bits += node + 1
        elif len(node) == 1:
            bits += 2
            todo.append((node[0], depth+1))
        else:
            f, x = node
            require(isinstance(f, int) or len(f) == 2, "redex in output")
            bits += 2
            todo.extend(((f, depth), (x, depth)))
    return bits


def scan():
    seen = set()
    counts = Counter()
    longest = 0
    misses = []
    for r, t in sources():
        bits = encode(t)
        require(len(bits) == 53 and closed(t) and parse(bits) == t, "source")
        require(bits not in seen, "duplicate")
        seen.add(bits)
        try:
            nf = normalize(t)
        except (Budget, RecursionError):
            try:
                name, _ = identify(t)
            except (ValueError, RecursionError):
                misses.append((r, bits))
                counts["miss"] += 1
            else:
                counts[classify(name)] += 1
        else:
            longest = max(longest, check_size(nf))
            counts["ordinary"] += 1
    print(len(seen), counts, "longest direct", longest, file=sys.stderr)
    require(len(seen) == 88393 and len(misses) == 154, "pass changed")
    require((1, BITS) in misses, "missing 53-bit candidate")
    print("r", "bits", "ascent53", sep="\t")
    for r, bits in misses:
        print(r, bits, int(bits == BITS), sep="\t")


if __name__ == "__main__":
    scan()
