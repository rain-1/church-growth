"""Reprice the tails missed by screen37. Preserve unresolved sources for further work."""
import argparse
from collections import Counter
import csv
from functools import lru_cache
from multiprocessing import Pool
import time
import signal

import blc
import ceiling34
import clocks34
import fixed34
import partial33
import partial_reset
import reject33
import reject34
import rivals33
import word_budget33
from blocks_bound import eta
from screen37 import stored, OUT, bound, simplify
from tier35 import reduce_pass


# The two leaders and the five old unresolved rows of note 293.
EXCEPTIONS = {
    partial_reset.BITS, blc.encode(fixed34.FIXED), blc.encode(fixed34.EVEN),
    "000101100001101000000101101110110",
    "000101100001100000010110111011010",
    "010001101000000101110011011000110",
    "010001101000000101011101011000110",
}


def shorter(t):
    bits = blc.encode(t)
    return len(bits) <= 34 and bits not in EXCEPTIONS


@lru_cache(32768)
def simple(t):
    if why := ceiling34.prove(t):
        return "ceiling-" + why
    if why := clocks34.prove(t):
        return "clock-" + why
    if why := reject34.reject34(t):
        return "reject-" + why
    if rivals33.power_trap(t):
        return "trap"
    if why := word_budget33.prove(t, maps=False):
        return "word-" + why
    if (why := fixed34.recognize(t)) and why not in ("fixed", "even-strip"):
        return "fixed-" + why
    if why := partial33.shift(t):
        return "shift-" + str(why)


def variants(f, g):
    return dict.fromkeys((g, eta(g), f, eta(f), reduce_pass(f)))


def bound_row(row):
    b = row["program"]
    f = blc.parse(b)
    g = blc.parse(row["rep"])
    if g != simplify(f):
        raise ValueError(b)
    ts = variants(f, g)
    for i, t in enumerate(ts):
        if shorter(t):
            return "low", f"{i}-archive"
        if i and (why := bound(t)) != "open":
            return "low", f"{i}-screen-{why}"
        if why := simple(t):
            return "low", f"{i}-{why}"
        if not i and (why := reject33.flow(t, 0, 2)):
            return "low", "0-flow-" + why
    wide = None
    for i, t in enumerate(ts):
        if why := partial33.basic(t):
            if why.startswith("word-"):
                wide = f"{i}-{why}"
            else:
                return "low", f"{i}-{why}"
    for i, t in enumerate(ts):
        if why := partial33.probes(t):
            return "low", f"{i}-{why}"
    if wide:
        return "wide", wide
    return "?", "?"


def stop(*unused):
    raise TimeoutError


def check(row):
    # Fail closed even for pathological arithmetic expressions in legacy probes.
    signal.signal(signal.SIGPROF, stop)
    signal.setitimer(signal.ITIMER_PROF, 1)
    try:
        return bound_row(row)
    except (RecursionError, OverflowError, TimeoutError):
        return "?", "resource"
    finally:
        signal.setitimer(signal.ITIMER_PROF, 0)


def run(n, workers):
    start = time.monotonic()
    with stored(OUT / f"screen{n}.csv") as src:
        rows = list(csv.DictReader(src))
    with (OUT / f"counts{n}.csv").open() as src:
        counts = {r["method"]: int(r["count"]) for r in csv.DictReader(src)}
    if (counts["open"] != len(rows) or sum(counts.values()) != blc.count("bits", n)
            or len({r["program"] for r in rows}) != len(rows)):
        raise ValueError(n)
    path = OUT / f"bounds{n}.csv"
    seen = Counter()
    with Pool(workers) as pool, path.with_suffix(".tmp").open("w", newline="") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(["rank", "program", "bound", "rule"])
        for i, (row, (status, why)) in enumerate(zip(rows, pool.imap(check, rows, 16), strict=True), 1):
            w.writerow([row["rank"], row["program"], status, why])
            seen[status] += 1
            if i % 5000 == 0:
                out.flush()
                print(n, i, seen, round(time.monotonic()-start), flush=True)
    path.with_suffix(".tmp").replace(path)
    print(n, seen, round(time.monotonic()-start), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs="*", default=[35, 36, 37])
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    for n in args.sizes:
        run(n, args.jobs)
