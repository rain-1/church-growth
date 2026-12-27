"""All-program screen at 35–37 bits. Use strict successes only, then bound tails."""
import argparse
from collections import Counter
import csv
from functools import lru_cache
import gzip
from multiprocessing import Pool
from pathlib import Path
import time
import signal

import blc
import partial29 as p
from ranges import terms
from screen33 import decide
from symbolic import app, lam, free, replace, small

OUT = Path("results/partial37")


def stored(path):
    if path.exists():
        return path.open()
    return gzip.open(path.with_suffix(".csv.gz"), "rt")


@lru_cache(32768)
def beta(t):
    if app(t) and lam(t[0]):
        return replace(t[0][0], t[1])
    if type(t) is int:
        return t
    return tuple(map(beta, t))


def simplify(f):
    for _ in range(12):
        g = beta(f)
        if g == f or not small(g, 80):
            return f
        f = g
    return f


@lru_cache(65536)
def bound(g):
    if lam(g):
        if not free(g[0]):
            return "constant"
        if lam(g[0]) and (not free(g[0][0]) or lam(g[0][0]) and lam(g[0][0][0])):
            return "binder"
    if p.nu.classify((g, p.N)) == p.nu.BAD:
        return "direct"
    return decide(g)


def stop(*unused):
    raise TimeoutError


def batch(job):
    signal.signal(signal.SIGPROF, stop)
    n, start, rows = job
    counts = Counter()
    residual = []
    for i, (f, (b, yes)) in enumerate(zip(terms(n, start, start + len(rows)), rows, strict=True)):
        if blc.encode(f) != b:
            raise ValueError((n, start+i, b))
        if yes:
            counts["strict"] += 1
            continue
        g = simplify(f)
        # No slow row can turn a timeout into a proof.
        signal.setitimer(signal.ITIMER_PROF, 1)
        try:
            label = bound(g)
        except (TimeoutError, RecursionError, OverflowError):
            label = "open"
        finally:
            signal.setitimer(signal.ITIMER_PROF, 0)
        counts[label] += 1
        if label == "open":
            residual.append((start+i, b, blc.encode(g)))
    return counts, residual


def jobs(n, size=2048):
    path = Path("results") / str(n) / "strict.csv.gz"
    with gzip.open(path, "rt") as src:
        reader = csv.reader(src)
        if next(reader)[:2] != ["program", "always"]:
            raise ValueError(path)
        start, rows = 0, []
        for b, status, *_ in reader:
            if len(b) != n or status not in ("yes", "no"):
                raise ValueError((n, b, status))
            rows.append((b, status == "yes"))
            if len(rows) == size:
                yield n, start, rows
                start += size
                rows = []
        if rows:
            yield n, start, rows


def run(n, workers):
    if n not in (35, 36, 37):
        raise ValueError(n)
    OUT.mkdir(exist_ok=True, parents=True)
    start = time.monotonic()
    counts = Counter()
    path = OUT / f"screen{n}.csv"
    with Pool(workers) as pool, path.with_suffix(".tmp").open("w", newline="") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(["rank", "program", "rep"])
        for i, (stats, subset) in enumerate(pool.imap(batch, jobs(n)), 1):
            counts.update(stats)
            w.writerows(subset)
            if i % 200 == 0:
                out.flush()
                print(n, counts.total(), counts["open"], round(time.monotonic()-start), flush=True)
    if counts.total() != blc.count("bits", n):
        raise ValueError(counts)
    path.with_suffix(".tmp").replace(path)
    with (OUT / f"counts{n}.csv").open("w", newline="") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(["method", "count"])
        w.writerows(sorted(counts.items()))
    print(n, counts, round(time.monotonic()-start), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs="*", default=[35, 36, 37])
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    for n in args.sizes:
        run(n, args.jobs)
