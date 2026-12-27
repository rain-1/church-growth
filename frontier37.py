"""Residual bounds and explicit unresolved lists. A divergence witness is separate."""
import argparse
from collections import Counter
import csv
from multiprocessing import Pool
import signal
import time

import blc
import coupled37
import odd37
import packet34
import period37
import reject33
import rivals33
from partial29 import display
from partial37 import OUT, simple, shorter, stop
from screen37 import stored, simplify, bound
from symbolic import I, app, lam, free, replace


def number(t, d):
    return t == d or app(t) and number(t[0], d) and number(t[1], d)


def trim(t, d=None):
    """Contract shrinking redexes inside out. Fold positive constant powers."""
    if type(t) is int:
        return t
    if lam(t):
        return (trim(t[0], None if d is None else d+1),)
    a, b = trim(t[0], d), trim(t[1], d)
    if d is not None and number(a, d) and lam(b) and (b == I or not free(b[0])):
        return b
    if lam(a):
        u = replace(a[0], b)
        if len(blc.encode(u)) < len(blc.encode((a, b))):
            return u
    return a, b


def contract(f):
    while True:
        t = (trim(f[0], 0),) if lam(f) else trim(f)
        if t == f:
            return f
        f = t


def lookup(f):
    t = contract(f)
    if t != f:
        if shorter(t):
            return "trim-archive"
        if (why := bound(t)) != "open":
            return "trim-" + why
        if why := simple(t):
            return "trim-" + why
    for i, g in enumerate(dict.fromkeys((f, t, simplify(f)))):
        if why := coupled37.prove(g):
            return f"coupled-{i}"
        if why := period37.bound(g):
            return f"period-{i}-{why}"
        if why := odd37.reject(g):
            return f"tower-{i}-{why}"
        if why := rivals33.uniform(g):
            return f"uniform-{i}-{why}"
        if path := packet34.certificate(g, limit=500):
            if not packet34.check(g, path):
                raise ValueError(f)
            p, k = path
            return f"subterm-{i}-{k}-{len(p)-k}"
    return "?"


def record(row):
    f = blc.parse(row["program"])
    result = row.copy()
    signal.signal(signal.SIGPROF, stop)
    signal.setitimer(signal.ITIMER_PROF, 0.6)
    try:
        try:
            proof = lookup(f)
        except (RecursionError, OverflowError, TimeoutError):
            proof = "resource"
        loss = ""
        if proof not in ("?", "resource"):
            result["bound"] = "low"
        else:
            signal.setitimer(signal.ITIMER_PROF, 0.6)
            try:
                if x := reject33.witness33(f):
                    loss = f"{x[1]}@{x[0]}"
            except (RecursionError, OverflowError, TimeoutError):
                pass
    finally:
        signal.setitimer(signal.ITIMER_PROF, 0)
    return dict(result, proof=proof, exclusion=loss, term=display(f))


def run(n, workers):
    start = time.monotonic()
    with stored(OUT / f"bounds{n}.csv") as src:
        rows = [r for r in csv.DictReader(src) if r["bound"] != "low"]
    path = OUT / f"rivals{n}.csv"
    seen = Counter()
    with Pool(workers) as pool, path.with_suffix(".tmp").open("w", newline="") as out:
        w = csv.DictWriter(out, fieldnames="rank program bound rule proof exclusion term".split(),
                           lineterminator="\n")
        w.writeheader()
        for row in pool.imap(record, rows, 4):
            w.writerow(row)
            seen[row["bound"], bool(row["exclusion"])] += 1
    path.with_suffix(".tmp").replace(path)
    print(n, seen, round(time.monotonic()-start), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs="*", default=[35, 36, 37])
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    for n in args.sizes:
        run(n, args.jobs)
