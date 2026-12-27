"""A syntax neighborhood and a sufficient growth test. See note 310."""
import argparse
from collections import Counter
import csv
from functools import cache
from multiprocessing import Pool
from pathlib import Path

from atlas import numeral
import blc
from negative42 import Graph, Limit, Loop
from partial29 import display
from symbolic import app, lam


@cache
def trees(bits, need):
    """Three variables in scope. Use every variable whose bit is set."""
    if bits < 2 or bits < 4*need.bit_count()-2+sum(i for i in range(3) if need & (1 << i)):
        return ()
    out = []
    if bits <= 4 and not (need & ~(1 << (bits-2))):
        out.append(bits-2)
    for k in range(2, bits-3):
        for a in trees(k, 0):
            for b in trees(bits-2-k, need & ~used(a)):
                out.append((a, b))
    return tuple(out)


@cache
def used(t):
    return 1 << t if type(t) is int else used(t[0]) | used(t[1])


def family(limit=49):
    """All lambda m. m (lambda g a y. body) m...m with body headed by y."""
    for trailing in (3, 2):
        for bits in range(2, limit-12-4*trailing+1):
            for t in trees(bits, 7):
                h = t
                while app(h):
                    h = h[0]
                if h != 0:
                    continue
                op = (((t,),),)
                body = 0, op
                for _ in range(trailing):
                    body = body, 0
                yield (body,), trailing


def sorts(t):
    """Sufficient derivations in the grammar of note 310.

    N = numeral, F = numerical map, T = transformer. Numerals admit
    all three sorts. The variables g, a, y have indices 2, 1, 0.
    """
    if type(t) is int:
        return ("NFT", "F", "T")[t]
    l, r = map(sorts, t)
    if "F" in l and "N" in r:
        return "NFT"
    if "T" in l and "F" in r:
        return "F"
    if "N" in l and "T" in r:
        return "T"
    return ""


def classify(f):
    """Recognize the two theorem schemas, including larger application trees."""
    if not lam(f):
        return ""
    body = f[0]
    operands = 0
    while app(body) and body[1] == 0:
        body = body[0]
        operands += 1
    if not app(body) or body[0] != 0:
        return ""
    op = body[1]
    for _ in range(3):
        if not lam(op):
            return ""
        op = op[0]

    def valid(t):
        return (type(t) is int and 0 <= t < 3 or
                app(t) and valid(t[0]) and valid(t[1]))

    if not valid(op):
        return ""
    if operands == 2:
        while app(op):
            op = op[0]
        return "shape" if op == 0 else ""
    if operands == 3 and "N" in sorts(op):
        return "map"
    return ""


def read(f, n, budget=2500, cap=32):
    """Observe at most cap consecutive unary letters under two lambdas."""
    g = Graph(budget)
    k = 0
    try:
        p = g.build((f, numeral(n)), ())
        step = g.node(("f",))
        seed = g.node(("x",))
        for a in (step, seed):
            h = g.head(p)
            if g.nodes[h][0] != "lam":
                return "shape"
            p = g.enter(h, a)
        seen = set()
        while k < cap:
            h = g.head(p)
            if h == seed:
                return str(k)
            if g.nodes[h][:2] != ("app", step):
                return "shape"
            if h in seen:
                return "cycle"
            seen.add(h)
            p = g.nodes[h][2]
            k += 1
        return str(cap) + "+"
    except Loop:
        return "cycle"
    except (Limit, RecursionError):
        return "?" if not k else f"{k}?"


def record(job):
    f, p = job
    b = blc.encode(f)
    return [len(b), p, b, display(f), classify(f)] + [read(f, n) for n in range(5)]


OUT = Path("results/omega47/neighbors.csv")


def run(jobs):
    """Count the two-operand family symbolically. Probe the other family."""
    counts = Counter()
    obs = Counter()
    seen = set()
    OUT.parent.mkdir(exist_ok=True, parents=True)
    with Pool(jobs) as pool, OUT.open("w", newline="") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(["bits", "operands", "program", "term", "theorem", "n0", "n1", "n2", "n3", "n4"])

        def candidates():
            for f, p in family():
                b = blc.encode(f)
                if len(b) > 49 or b in seen or blc.parse(b) != f:
                    raise ValueError(b)
                seen.add(b)
                counts[p] += 1
                if p == 3:
                    yield f, p
                elif classify(f) != "shape":
                    raise ValueError(f)

        for r in pool.imap(record, candidates(), 32):
            obs[r[7]] += 1
            if r[4]:
                counts[r[4]] += 1
            w.writerow(r)
    print("Two operands, all excluded by shape:", counts[2])
    print("Three operands:", counts[3], "at input two:", dict(obs))
    print("Three operands, strict and eventually below P:", counts["map"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--lookup", metavar="BLC")
    args = parser.parse_args()
    if args.lookup:
        print(classify(blc.parse(args.lookup)) or "unknown")
    else:
        run(args.jobs)
