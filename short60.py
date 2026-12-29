"""Reproduce reports 464 and 467. Pass a path to the sibling Lambweh checkout.

python3 -BO short60.py trees ../lambweh > /tmp/trees60.tsv
python3 -BO short60.py orders ../lambweh > /tmp/orders60.tsv
"""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import subprocess
import sys
import tempfile

import literal49
from compress49 import contexts
from ladder51 import H
from normal_size import Limit, trees as readback
from tick_census import Budget, normalize
from verify_61 import closed, encode, parse, require, step, trees

HERE = Path(__file__).resolve().parent


def report(*args):
    print(*args, file=sys.stderr, flush=True)


def build(src, target, *opts):
    subprocess.run(["g++", "-std=c++17", "-O3", *opts, src, "-o", target], check=True)


def lazy(tmp, lamb):
    # The full mode adds two bits. With 62 bits including that binder,
    # even a variable-only lower bound gives at most 31 syntax nodes.
    source = (lamb/"lazy_flow.cc").read_text()
    guard = "if (b.size() > 60)"
    require(source.count(guard) == 1, "unexpected lazy_flow.cc")
    (tmp/"lazy.cc").write_text(source.replace(guard, "if (b.size() > 62)"))
    exe = tmp/"lazy"
    build(tmp/"lazy.cc", exe, "-I", lamb)
    return exe


def abstract(ctx):
    """Replace the sole hole by a fresh variable at the correct depth."""
    it = iter(ctx)

    def visit(d):
        c = next(it)
        if c == '@':
            return d+1
        if c == '1':
            n = 1
            while next(it) == '1':
                n += 1
            require(n <= d, "open context")
            return n
        if next(it) == '0':
            return visit(d+1),
        return visit(d), visit(d)

    t = visit(0),
    require(next(it, None) is None and ctx.count('@') == 1, "context")
    return t


def word(t):
    if t == 1:
        return 'h'
    require(len(t) == 2, "unexpected binder")
    return 'a' + word(t[0]) + word(t[1])


@lru_cache(None)
def compare(x, y, fuel=12):
    """Return one of <, =, ? for labels in report 466. No large integers."""
    if x == y:
        return '='
    if y == 1 or fuel == 0:
        return '?'
    k, l = y

    def le(a, b):
        return compare(a, b, fuel-1) != '?'

    if x == 1 or le(x, k) or le(x, l):
        return '<'
    i, j = x
    # At least one coordinate is strictly smaller.
    if le(i, k) and le(j, l):
        return '<'
    # If i < k, then c_(k-1)(0) >= k, leaving at least three more
    # calls of a row at least as large as i.
    if compare(i, k, fuel-1) == '<' and le(j, k):
        return '<'
    # c_(i+1)(0) uses at least four c_i applications.
    if compare(i, k, fuel-1) == '<' and le(j, (i, (i, 1))):
        return '<'
    return '?'


def pure(tmp, flow):
    exe = tmp/"pure"
    build(HERE/"pure60.cpp", exe)
    run = subprocess.run([exe], text=True, capture_output=True, check=True)
    stats = [tuple(map(int, s.split())) for s in run.stderr.splitlines()]
    require(len(stats) == 28, "sizes")
    for n, total, _, _, _ in stats:
        require(total == literal49.marked(n, 0, 1), "independent count")
    shapes = {}
    pending = []
    hits = 0
    for line in run.stdout.splitlines():
        p, b = line.split()
        t = abstract(b)
        if p == '?':
            pending.append(encode(t))
            continue
        hits += 1
        # Independently check every positive using the Python evaluator.
        nf = normalize(t)
        require(nf == (nf[0],) and word(nf[0]) == p, "closure agreement")
        bits = b.replace('@', encode(H))
        require(len(bits) <= 60 and encode(parse(bits)) == bits, "literal")
        if nf[0] not in shapes or len(bits) < len(shapes[nf[0]]):
            shapes[nf[0]] = bits
    require(not literal49.flow(flow, pending, 14000, (2, 3, 4)), "unsettled context")
    require((sum(s[1] for s in stats), hits, len(pending), len(shapes)) ==
            (1027872, 24410, 441, 72), "expansion partition")
    require(hits == sum(s[2] for s in stats), "tree count")
    report("contexts 1027872, expansions", hits, "shapes", len(shapes))
    records = set()
    for n in range(33, 61):
        active = [x for x in shapes if len(shapes[x]) <= n]
        winner, = [x for x in active if all(compare(y, x) != '?' for y in active)]
        if winner not in records:
            report("record", n, word(winner), shapes[winner])
            records.add(winner)
    print("bits", "source", "tree", "record", sep="\t")
    for x, b in sorted(shapes.items(), key=lambda p: (len(p[1]), p[1])):
        print(len(b), b, word(x), int(x in records), sep="\t")


def pattern(t):
    if t == -1:
        return '@'
    if isinstance(t, int):
        return encode(t)
    return ('00' if len(t) == 1 else '01') + ''.join(map(pattern, t))


def shapes():
    for order in permutations((1, 2, 3, -1)):
        for t in trees(order):
            yield pattern((((t,),),))


def templates(limit):
    seen = set()
    for n, t in contexts(0, limit, lambda r, b: (-1, b)):
        code = pattern(t)
        start = code.index('@')
        require(code[start-2:start] == "01" and code.count('@') == 1, "marker")
        code = code[:start-2] + code[start:]
        require(len(code)+20 == n, "length")
        if code not in seen:
            seen.add(code)
            yield n, code


def decoration(t):
    # Positive-index grammar x | f w | (lambda y. w y) with y fresh.
    if isinstance(t, int) or len(t) != 1 or isinstance(t[0], int) or len(t[0]) != 1:
        return None
    w = t[0][0]
    depth = n = 0
    while isinstance(w, tuple):
        if len(w) == 2 and w[0] == depth+2:
            n += 1
            w = w[1]
        elif len(w) == 1 and isinstance(w[0], tuple) and len(w[0]) == 2 and w[0][1] == 1:
            depth += 1
            w = w[0][0]
        else:
            return None
    if n and w == depth+1:
        return n


def small_spine(t):
    """Try a finite tree of decorated numerals. Bound all exponents by tower height."""
    budget = 100

    def go(t, d):
        nonlocal budget
        if d > 12:
            return False
        for _ in range(10):
            budget -= 1
            if budget <= 0 or literal49.size(t) > 400:
                return False
            try:
                n = decoration(normalize(t, fuel=300))
            except Budget:
                n = None
            if n:
                return n <= 256
            if len(t) == 1:
                return False
            if go(t[0], d+1) and go(t[1], d+1):
                return True
            t = step(t)
        return False

    try:
        for i in range(30):
            u = t
            while len(u) == 1 and closed(u[0]):
                u = u[0]
            if go(u, 0):
                return i
            if len(t) == 1 or literal49.size(t) > 1800:
                return None
            t = step(t)
            budget = 100
    except RecursionError:
        pass
    return None


def orders(tmp, flow):
    exe = tmp/"perm"
    build(HERE/"permuted60.cpp", exe)
    with tempfile.TemporaryFile(mode='w+') as gen:
        for s in shapes():
            print(s, file=gen)
        for n, code in templates(60):
            print(n, code, file=gen)
        gen.seek(0)
        run = subprocess.run([exe], stdin=gen, text=True, capture_output=True, check=True)
    stats = [tuple(map(int, s.split())) for s in run.stderr.splitlines()]
    total = sum(s[1] for s in stats)
    cases = dict(line.split() for line in run.stdout.splitlines())
    require(total == 57415320 and sum(s[2] for s in stats) == len(cases) == 25206,
            "screen coverage")
    for b in cases:
        require(encode(parse(b)) == b, "closed syntax")
    high = max((s[3], s[0]) for s in stats)
    require(high == (38275, 60), "ordinary maximum")
    report(total, "marked tests,", len(cases), "distinct cutoffs")
    report("largest ordinary", *high)
    rest = literal49.flow(flow, list(cases), 3000, (2, 3, 4))
    report("lazy flow", len(cases)-len(rest))
    counts = Counter()
    unknown = []
    for b in rest:
        k = literal49.classify(parse(b))
        counts[k] += 1
        if k == 'unknown':
            unknown.append(b)
    report("abstract classification", dict(counts))
    rest = literal49.flow(flow, unknown, 7300, (1, 11, 5, 13, 22, 6))
    rest = literal49.flow(flow, rest, 14000, (7, 9, 15, 17, 23, 24, 31, 32, 34))
    report("extra flow", len(unknown)-len(rest))

    def zero(t):
        return t-1 if isinstance(t, int) else tuple(map(zero, t))

    print("bits", "source", "rule", "term", sep="\t")
    remaining = Counter()
    high = 0
    decorated = 0
    for b in rest:
        t = parse(b)
        try:
            n = readback(zero(t), limit=6000).bits
        except (Limit, RecursionError):
            if small_spine(t) is not None:
                decorated += 1
                continue
            remaining[len(b)] += 1
            print(len(b), b, cases[b], literal49.shown(t), sep="\t")
        else:
            high = max(high, n)
    report("shared", len(rest)-sum(remaining.values())-decorated, "largest size bit length", high.bit_length())
    report("decorated", decorated, "remaining", dict(remaining))
    require(decorated == 26 and remaining == {57: 30, 58: 44, 59: 107, 60: 171},
            "residual partition")


if __name__ == "__main__":
    require(len(sys.argv) == 3 and sys.argv[1] in ("trees", "orders"),
            "usage: short60.py trees|orders ../lambweh")
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        check = pure if sys.argv[1] == "trees" else orders
        check(tmp, lazy(tmp, Path(sys.argv[2])))
