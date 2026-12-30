"""Follow up 39-41, replaying only successful methods without timers. Note 501."""
import argparse
from collections import Counter
import csv
import gzip
from multiprocessing import Pool
from pathlib import Path
import signal
import time

import blc
import frontier37
import head_models
import partial37
import portfolio495 as native
import ranges
import residual495
import screen37
import small495

OUT = Path("results/round501")


def pending(n):
    old = set(residual495.ranks(n))
    with gzip.open(native.path(n, True), "rb") as f:
        for line in f:
            if line.endswith(b",-1,0,-2,0\n"):
                k = int(line.partition(b",")[0])
                old.remove(k)
                yield k


def timed(seconds, fn, *args):
    signal.signal(signal.SIGPROF, partial37.stop)
    try:
        try:
            signal.setitimer(signal.ITIMER_PROF, seconds)
            return fn(*args)
        finally:
            signal.setitimer(signal.ITIMER_PROF, 0)
    except (TimeoutError, RecursionError, OverflowError):
        return None


def search(s, b, t, g):
    if timed(.004, small495.grammar, b):
        return "grammar"
    if s.startswith("01"):
        for d in (0, 1, 2):
            if head_models.analyze(b, d, 600, 0):
                return "head-" + str(d)
    if (why := timed(.004, screen37.bound, g)) and why != "open":
        return "screen-" + why
    row = timed(.005, partial37.bound_row, {"program":s, "rep":t})
    if row and row[0] != "?":
        return "tail-" + row[1]
    if (why := timed(.005, frontier37.lookup, b)) and why != "?":
        return "lookup-" + why
    return "open"


def task(job):
    n, k, rule = job
    s = ranges.program(n, k)
    b = blc.parse(s)
    g = screen37.simplify(b)
    t = blc.encode(g)
    if rule is None:
        rule = search(s, b, t, g)
    elif rule != "open" and not small495.check(rule, s, t):
        raise ValueError((n, k, rule))
    return k, rule


def jobs(n, discover):
    if discover:
        for k in pending(n):
            yield n, k, None
    else:
        with gzip.open(OUT/f"follow{n}.csv.gz", "rt") as f:
            for k, row in zip(pending(n), csv.DictReader(f), strict=True):
                if str(k) != row["rank"] or not row["method"]:
                    raise ValueError((n,k,row))
                yield n, k, row["method"]


def run(n, discover, workers):
    start = time.monotonic()
    stats = native.summarize(n, True)
    print(*stats, flush=True)
    statsfile = OUT/f"deep{n}.csv"
    if discover:
        with statsfile.open("w") as f:
            csv.writer(f, lineterminator="\n").writerows([native.HEADER, stats])
    else:
        with statsfile.open() as f:
            if list(csv.reader(f)) != [native.HEADER, stats]:
                raise ValueError(n)
    counts = Counter()
    dest = OUT/f"follow{n}.csv.gz"
    tmp = OUT/f"follow{n}.tmp"
    with (Pool(workers, maxtasksperchild=250) as pool, tmp.open("wb") as file,
          gzip.GzipFile("", "wb", fileobj=file, mtime=0) as out):
        out.write(b"rank,method\n")
        for i, (k, rule) in enumerate(pool.imap(task, jobs(n, discover), 64), 1):
            counts[rule.split("-")[0]] += 1
            if "," in rule:
                raise ValueError(rule)
            out.write(f"{k},{rule}\n".encode())
            if i % 10000 == 0:
                print(n, i, round(time.monotonic()-start), counts, flush=True)
    if i != int(stats[-2]):
        raise ValueError((n, i))
    if discover:
        tmp.replace(dest)
    else:
        tmp.unlink()
    print("done", n, i, round(time.monotonic()-start), counts, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sizes", nargs="*", type=int, default=[39,40,41])
    p.add_argument("--jobs", type=int, default=3)
    p.add_argument("--native", action="store_true")
    p.add_argument("--discover", action="store_true")
    args = p.parse_args()
    OUT.mkdir(exist_ok=True, parents=True)
    if args.native:
        native.compile_cpp()
    for n in args.sizes:
        if args.native:
            native.scan(n, True)
        run(n, args.discover, args.jobs)
