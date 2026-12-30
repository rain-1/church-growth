"""Replay extra proofs, retain overlaps at 38 bits and publish the remaining ranks."""
import argparse
from collections import Counter
import csv
import gzip
import io
from multiprocessing import Pool
import time

import blc
import collapse500
import frames502
import graph505
import guard503
import ranges
import small495
import transport504
from sweep501 import OUT, timed, screen37, frontier37, partial37


def collapse(b):
    if collapse500.prove(b) or (collapse500.prove(b, 0) and collapse500.prove(b, 1)):
        return "fixed"


def retry(b):
    s = blc.encode(b)
    if s.startswith("01"):
        for d in (3, 4, 5):
            if small495.head_models.analyze(b, d, 600, 0):
                return "head-" + str(d)
    g = screen37.simplify(b)
    t = blc.encode(g)
    if (why := timed(.013, screen37.bound, g)) and why != "open":
        return "screen-" + why
    row = timed(.018, partial37.bound_row, {"program":s, "rep":t})
    if row and row[0] != "?":
        return "tail-" + row[1]
    if (why := timed(.012, frontier37.lookup, b)) and why != "?":
        return "lookup-" + why


def initialize():
    for n in (3,4):
        guard503._pack(n)


def solve(job):
    n, k, graph, saved = job
    s = ranges.program(n, k)
    b = blc.parse(s)
    labels = ["graph"] if graph else []
    if n == 38:
        # Measure all the new methods independently on these 955.
        for method in (guard503.prove, frames502.prove, transport504.prove):
            if found := method(b):
                labels.append(found)
    elif saved is None:
        if not graph:
            rule = (timed(.030, guard503.prove, b) or timed(.010, frames502.prove, b)
                    or timed(.012, transport504.prove, b) or timed(.009, collapse, b)
                    or retry(b))
            if rule:
                labels.append(rule)
    elif saved != "open" and not graph:
        if saved.startswith("guard"):
            ok = guard503.prove(b) == saved
        elif saved.startswith("frame"):
            ok = frames502.prove(b) == saved
        elif saved == "transport":
            ok = transport504.prove(b) == saved
        elif saved == "fixed":
            ok = collapse(b) == saved
        else:
            t = blc.encode(screen37.simplify(b))
            ok = small495.check(saved, s, t)
        if not ok:
            raise ValueError((n, k, saved))
        labels.append(saved)
    rule = "|".join(labels) if labels else "open"
    if saved is not None and rule != saved:
        raise ValueError((n, k, saved, rule))
    return k, rule


def group(method):
    if method.startswith("guard"):
        return "guard"
    return method.split("-")[0]


def run(n, discover, workers):
    start = time.monotonic()
    keys = list(graph505.candidates(n))
    graph = graph505.load(n)
    if graph.keys() - set(keys):
        raise ValueError(n)
    dest = OUT/f"extra{n}.csv.gz"
    if discover:
        tasks = [(n,k,k in graph,None) for k in keys]
    else:
        tasks = []
        with gzip.open(dest, "rt") as f:
            for k, row in zip(keys, csv.DictReader(f), strict=True):
                if str(k) != row["rank"] or not row["method"]:
                    raise ValueError((n,k,row))
                tasks.append((n,k,k in graph,row["method"]))
    counts = Counter()
    overlaps = Counter()
    data = io.StringIO()
    out = csv.writer(data, lineterminator="\n")
    out.writerow(["rank","method"])
    with Pool(workers, initializer=initialize) as pool:
        for i, (k, rule) in enumerate(pool.imap(solve,tasks,32),1):
            out.writerow([k,rule])
            tag = tuple(map(group,rule.split("|")))
            counts[tag[0]] += 1
            overlaps[tag] += 1
            if i%1000 == 0:
                print(n,i,round(time.monotonic()-start),counts,flush=True)
    if discover:
        with dest.open("wb") as file, gzip.GzipFile("", "wb", fileobj=file, mtime=0) as out:
            out.write(data.getvalue().encode())
    if n == 38:
        print(overlaps, flush=True)
    print("done",n,len(keys),round(time.monotonic()-start),counts,flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sizes", type=int, nargs="*", default=[38,39,40,41])
    p.add_argument("--discover", action="store_true")
    p.add_argument("--jobs", type=int, default=3)
    args = p.parse_args()
    for n in args.sizes:
        run(n, args.discover, args.jobs)
