"""Give the grammar a different view of the same (tail of the) sequence."""
import argparse
from collections import Counter
import csv
from multiprocessing import Pool
import time

import blc
from finish501 import OUT, graph505, guard503, initialize, ranges, screen37, timed


def successor(b, after):
    # Under the three binders j, f, x form f (j f x) or j f (f x).
    u = (1, ((2, 1), 0)) if after else ((2, 1), (1, 0))
    return ((b, ((u,),)),)


def classify(b, n, j):
    large = (3, 4) if n == 38 else (3,)
    if j == 0:
        return guard503.prove(b, large, fuel=5)
    if j == 1:
        v = screen37.simplify(b)
        if b != v:
            return guard503.prove(v, large, fuel=3)
    if j in (2,3):
        v = screen37.simplify(successor(b, j==2))
        return guard503.prove(v, large, fuel=2)


def solve(job):
    n, k = job
    b = blc.parse(ranges.program(n,k))
    for j in range(4):
        if label := timed(.070 if n==38 else .012, classify, b, n, j):
            return n,k,j,label


def load(n):
    rows = {}
    with (OUT/f"refine{n}.csv").open() as f:
        for r in csv.DictReader(f):
            k = int(r["rank"])
            j = int(r["view"])
            if k in rows or j not in range(4):
                raise ValueError(r)
            rows[k] = (j,r["method"])
    return rows


def run(sizes, workers, discover):
    start = time.monotonic()
    with Pool(workers, initializer=initialize) as pool:
        for n in sizes:
            keys = list(graph505.candidates(n, True))
            dest = OUT/f"refine{n}.csv"
            counts = Counter()
            if discover:
                jobs = ((n,k) for k in keys)
                with dest.open("w") as file:
                    out = csv.writer(file, lineterminator="\n")
                    out.writerow(["rank","view","method"])
                    for i,row in enumerate(pool.imap(solve,jobs,16),1):
                        if row:
                            out.writerow(row[1:])
                            counts[row[2]] += 1
                        if i%1000 == 0:
                            print(n,i,counts,round(time.monotonic()-start),flush=True)
            else:
                rows = load(n)
                if rows.keys()-set(keys):
                    raise ValueError(n)
                for k, (j, label) in rows.items():
                    b = blc.parse(ranges.program(n,k))
                    if classify(b, n, j) != label:
                        raise ValueError((n,k,j,label))
                    counts[j] += 1
            print("done", n, len(keys), counts, round(time.monotonic()-start), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sizes", type=int, nargs="*", default=[38,39,40,41])
    p.add_argument("--discover", action="store_true")
    p.add_argument("--jobs", type=int, default=3)
    args = p.parse_args()
    run(args.sizes, args.jobs, args.discover)
