"""One proof per shared reduct. Keep a representative for each class."""

import csv
import signal
import sys
from collections import Counter
from multiprocessing import Pool

import atlas
import blc
import carrier
import dag38
import numerals
import ranges
import tail_flow
from flow44 import pending
from phases44 import WORK


def stop(*args):
    raise TimeoutError


def quick(item):
    try:
        return attempt(item)
    except TimeoutError:
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)
        return "open", "budget", 0


def attempt(item):
    n, r, b = item
    g = blc.parse(b)
    signal.signal(signal.SIGVTALRM, stop)
    signal.setitimer(signal.ITIMER_VIRTUAL, 0.1)
    try:
        # Expanded reducts often conceal a small divergent core.
        f = blc.parse(ranges.program(n, r)) if len(b) > n + 6 else g
        for i in range(2):
            ok = numerals.concrete(f, i, 128)
            if ok is False:
                return "no", "shape", i
            if ok is None:
                if tail_flow.find((f, atlas.numeral(i)), depth=3, budget=600):
                    return "no", "flow", i
                if numerals.concrete(f, i, 5000) is not True:
                    return "open", "head", i
        rule = numerals.proof(g, 2)
        if rule:
            return "yes", rule, 2
        if p := carrier.prove(g):
            return p[0], "carrier", p[1]
        for i in range(2, 8):
            ok = numerals.concrete(g, i, 120)
            if ok is False:
                return "no", "shape", i
            if ok is None:
                if dag38.classify(g, i) == "-":
                    return "no", "dag-point", i
                break
        else:
            if numerals.proof(g, 8):
                return "yes", "late", 8
        return "open", "tail", 2
    except (TimeoutError, RecursionError, OverflowError):
        return "open", "budget", 0
    finally:
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)


def phase(n, pool, seen):
    reps = {}
    for r, b in pending(n):
        if b not in seen:
            reps.setdefault(b, r)
    stats = Counter()
    path = WORK / f"quick{n}"
    tmp = path.with_suffix(".tmp")
    with tmp.open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        items = ((n, r, b) for b, r in reps.items())
        for (b, r), row in zip(reps.items(), pool.imap(quick, items, chunksize=20), strict=True):
            writer.writerow((r, b, *row))
            stats[row[1]] += 1
            if stats.total() % 20000 == 0:
                print(n, stats.total(), len(reps), stats, flush=True)
    tmp.replace(path)
    seen.update(reps)
    print(n, "complete", len(reps), stats, flush=True)


if __name__ == "__main__":
    seen = set()
    with Pool(5) as pool:
        for i in map(int, sys.argv[1:]):
            phase(i, pool, seen)
