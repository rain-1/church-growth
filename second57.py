"""Report 472. A rigid-variable quotient, plus two reductions to composition words.

python3 -BO second57.py                 # check the seven rows and the launches
python3 -BO second57.py --all           # TSV of other solved node counts as well
"""

import argparse
import csv
from functools import lru_cache
from pathlib import Path
import sys

from relay49 import contract
from verify_61 import M, app, closed, encode, parse, require, step

TABLE = Path(__file__).parent / "results" / "orders60.tsv"
BODIES = {
    107: app(M, 2, (3, 1)),
    111: (M, app(3, 1, 2)),
    113: app(M, (3, 1), 2),
    114: app(M, 3, 1, 2),
    115: (M, (3, (2, 1))),
    116: (M, app(3, 2, 1)),
    118: app(M, (3, 2), 1),
}
COUNTS = {
    107: 3225,
    111: 162601910323100428017422801909662157222284162458182675819093342295872945629,
    113: 4495746316,
    114: 36554797186356257,
    116: 14095752504880279,
}


class Cutoff(Exception):
    pass


def count_nodes(t, cap=5000):
    """Count ordinary tree nodes, forgetting all variables introduced in readback.

    Positive de Bruijn indices are bound. Zero is the common rigid symbol.
    Pair IDs occupy a separate range. Use only on closed BLC terms.
    """
    require(closed(t), "open input")
    first = len(encode(t)) + 1
    nodes = [None] * first

    @lru_cache(None)
    def node(f, a=-1):
        if len(nodes) > 7*cap:
            raise Cutoff
        nodes.append((f, a))
        return len(nodes)-1

    def pack(v):
        return v if isinstance(v, int) else node(*map(pack, v))

    @lru_cache(None)
    def sub(v, a, d=1):
        if v < first:
            require(v <= d, "open closure")
            return a if v == d else v
        f, z = nodes[v]
        if z == -1:
            return node(sub(f, a, d+1))
        return node(sub(f, a, d), sub(z, a, d))

    calls = 0

    @lru_cache(None)
    def size(v):
        nonlocal calls
        calls += 1
        if calls > cap:
            raise Cutoff
        stack = []
        for _ in range(cap):
            if v == 0:
                return 1 + len(stack) + sum(size(z) for z in stack)
            f, z = nodes[v]
            if z != -1:
                stack.append(z)
                v = f
            elif stack:
                v = sub(f, stack.pop())
            else:
                return 1 + size(sub(f, 0))
        raise Cutoff

    try:
        return size(pack(t))
    except (RecursionError, Cutoff):
        return None
    finally:
        size.cache_clear()
        sub.cache_clear()
        node.cache_clear()


def check_words(rule, T):
    """Check equations in free variables. 1 is the last free argument."""
    D = T, T
    if rule == 115:
        # T y v -> lambda z.M(y(v z)).
        j = ((M, (3, (2, 1))),)
        u = contract(app(T, 2, 1), (0,))
        require(contract(u, ()) == j, "J")
        # D f v -> L((M . (f v))^2), dot for composition.
        h = app(D, 2, 1)
        for p in [(0, 0), (0,), (), (), (0, 0), (0,)]:
            h = contract(h, p)
        arg = (4, 3)
        require(h == (((M, (arg, app(T, arg, 2, 1))),),), "outer square")
        for p in [(0, 0), (0,), ()]:
            h = contract(h, (0, 0, 1, 1) + p)
        require(h == (((M, (arg, (M, (arg, (2, 1))))),),), "inner square")
        n = 1
        for c in "JUJUU"*2:
            n = n+2 if c == "J" else 1+2*(n+1)
        print(rule, "symbols", n, "rank", 7)
    else:
        # T f x -> M (f x), D x -> lambda z.M(x (M(x z))).
        h = contract(app(T, 2, 1), (0,))
        h = contract(h, ())
        z = contract(contract(h, (0, 0)), (0,))
        require(z == (((3, 2), ((3, 2), 1)),), "two copies")
        n = 1
        for _ in range(4):
            for _ in range(4):
                n = 2*(n+1)
            n *= 2
        print(rule, "symbols", n, "rank", 1)


def rows():
    with TABLE.open() as f:
        yield from csv.DictReader(f, delimiter="\t")


def check():
    for row in list(rows())[8:15]:
        r = int(row["rule"])
        T = (((BODIES[r],),),)
        X = ((1, (1, T)),)
        src = ((app(1, 1),), X)
        b = row["source"]
        require(parse(b) == src and len(b) == 57 and encode(src) == b, "source")
        A = (T, (T, T))
        h = step(step(step(src)))
        h = contract(h, (0,))
        h = contract(h, (1, 0))
        require(h == (A, (A, T)), "common launch")
        if r in COUNTS:
            n = count_nodes(src)
            require(n == COUNTS[r], "node count")
            print(r, n)
        else:
            check_words(r, T)


def all_rows():
    print("row", "bits", "rule", "nodes", sep="\t")
    for i, row in enumerate(rows(), 1):
        n = count_nodes(parse(row["source"]))
        if n is not None:
            print(i, row["bits"], row["rule"], n, sep="\t")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--all", action="store_true")
    args = cli.parse_args()
    sys.setrecursionlimit(4000)
    all_rows() if args.all else check()
