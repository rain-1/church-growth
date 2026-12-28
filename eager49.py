"""Report 410. Intersection labels for full divergence in lambda-I.

A table alone suffices. No assignment to lambda sites is trusted.
"""
import csv
import gzip
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys

from verify_61 import closed, encode, parse, require, step

TABLES = [
    "000000005035012345033033035335055355",
    "000002012",
    "0000000202000222",
    "0000001301310333",
    "0000000202000322",
    "0000000200000222",
    "0000000414013340111404444",
    "0000000304033110000404444",
    "0000000144011430044401444",
    "0000000144014130044404444",
    "0000000304013310330004434",
    "0000000214012340121404444",
    "0000000224012440224204244",
    "0000000224012340222204244",
    "000000004405035544014141044404055545",
    "000000004025004545004045012345015555",
    "000000005025055545055045012345055555",
]


@lru_cache(100000)
def free(t):
    if isinstance(t, int):
        return (t,)
    if len(t) == 1:
        return tuple(i-1 for i in free(t[0]) if i > 1)
    return tuple(sorted(set(free(t[0])) | set(free(t[1]))))


@lru_cache(100000)
def relevant(t):
    if isinstance(t, int):
        return True
    if len(t) == 1 and 1 not in free(t[0]):
        return False
    return all(map(relevant, t))


def compile_table(code):
    n = isqrt(len(code))
    require(2 <= n <= 10 and n*n == len(code) and code.isdigit(), "shape")
    app = [list(map(int, code[i*n:i*n+n])) for i in range(n)]
    dom = range(1, n)
    for x in range(n):
        require(not app[0][x] and not app[x][0], "strict zero")
        for f in dom:
            u, v = app[f][x], app[-1][x]
            require(u < n and (u == 0 or u == v or v == n-1), "left monotonicity")
    bottom = frozenset([0])

    @lru_cache(100000)
    def infer(t, args):
        # The key retains only free variables actually used in t.
        if isinstance(t, int):
            return frozenset(args)
        env = dict(zip(free(t), args, strict=True))
        if len(t) == 2:
            f, a = t
            left = infer(f, tuple(env[i] for i in free(f)))
            if 0 in left:
                return bottom
            right = infer(a, tuple(env[i] for i in free(a)))
            if 0 in right:
                return bottom
            return frozenset(app[x][y] for x in left for y in right)
        u = t[0]
        labels = set(dom)
        for x in dom:
            child = infer(u, tuple(env[i-1] if i > 1 else x for i in free(u)))
            if not child:
                return frozenset()
            if 0 not in child:
                labels = {f for f in labels if app[f][x] == n-1 or app[f][x] in child}
                if not labels:
                    break
        return frozenset(labels)

    def accepted(t):
        return not free(t) and relevant(t) and 0 in infer(t, ())

    return accepted


def prefix(bits):
    """Stop as soon as a closed relevant core is exposed."""
    t = parse(bits)
    require(closed(t) and encode(t) == bits, "source")
    path = ""
    for _ in range(9):
        if len(t) == 1 and closed(t[0]):
            t = t[0]
            path += "p"
        elif relevant(t):
            return t, path or "-"
        elif len(t) == 2 and len(encode(t)) < 100:
            t = step(t)
            path += "h"
        else:
            break
    return None


def screen(inputs):
    with gzip.open(inputs, "rb") as f:
        blob = f.read()
    require(sha256(blob).hexdigest() ==
            "9fa17eb7ac32ac7f0ed4a08fc356720b37ba410285aea15ff9a68905e4ad105d", "input")
    rows = [r["input"] for r in csv.DictReader(blob.decode().splitlines())]
    require(len(rows) == len(set(rows)) == 27085, "sample")
    # Exclude every source in Melo's wrapper. These motivated the models.
    test = [b for b in rows if not b.startswith("01000110100001100110")]
    cores = {b: p for b in test if (p := prefix(b))}
    print(len(test), "outside wrapper", len(cores), "eligible", file=sys.stderr)
    proofs = {}
    for i, code in enumerate(TABLES, 1):
        check = compile_table(code)
        fresh = {b: (path, i) for b, (t, path) in cores.items() if b not in proofs and check(t)}
        proofs.update(fresh)
        print(i, len(fresh), len(proofs), file=sys.stderr, flush=True)
    print("blc", "prefix", "table", sep="\t")
    for b in sorted(proofs):
        print(b, *proofs[b], sep="\t")


if __name__ == "__main__":
    require(len(sys.argv) == 2, "path to remaining49.csv.gz")
    screen(Path(sys.argv[1]))
