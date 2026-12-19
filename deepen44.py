"""Refine unresolved reducts, always retaining the representative rank."""

import csv
import signal
import sys
import time
from collections import Counter
from multiprocessing import Pool

import atlas
import balance40
import blc
import dag38
import families38
import families40
import head36
import numerals
import observe40
import power35
import powers40
import probes
import proof38
import ranges
import stack40
import tail_flow
from prove44 import WORK, stop


def head(f, k):
    t = f, atlas.numeral(k)
    for mode in (1, 0):
        for d in (1, 2, 3, 4):
            if tail_flow.analyze(t, d, 2000, mode):
                return "no", "full-flow", k
    if head36.pump(t):
        return "no", "head-pump", k


def deep(row):
    try:
        return attempt(row)
    except TimeoutError:
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)
        return "open", "budget", row[-1]


def attempt(row):
    n, r, b, name, k = row
    f = blc.parse(ranges.program(n, int(r)))
    g = blc.parse(b)
    signal.signal(signal.SIGVTALRM, stop)
    signal.setitimer(signal.ITIMER_VIRTUAL, 0.12)
    try:
        if name == "head":
            return head(f, int(k)) or ("open", "head", k)
        if name == "budget" and not all(numerals.concrete(f, i) is True for i in (0, 1)):
            return "open", "budget", k
        # The quick tail has already checked 0 and 1.
        if (p := balance40.decide(g)) or (p := families40.decide(g)):
            return "yes", p, 2
        if p := dag38.decide(g):
            return p[:3]
        if probes.infer(g):
            return "yes", "observations", 2
        if p := proof38.infer(g) or families38.decide(g):
            return p[:3]
        if powers40.evaluate(g):
            return "yes", "powers", 2
        for i in range(2, 8):
            c = dag38.classify(g, i, 24)
            if c == "-":
                return "no", "dag24", i
            if c != "+":
                if (p := power35.abstract(g, i)) and p[0] in ("short", "long", "fork"):
                    return "no", p[0], i
                if numerals.concrete(g, i, 500) is not True:
                    break
        else:
            if stack40.prove(g):
                return "yes", "stack", 8
            if observe40.prove(g):
                return "yes", "automaton", 8
        if powers40.evaluate(g, deep=True):
            return "yes", "nested-powers", 2
        return "open", "tail", 2
    except (TimeoutError, RecursionError, OverflowError):
        return "open", "budget", k
    finally:
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)


def phase(n, pool):
    src = WORK / f"quick{n}"
    while not src.exists():
        time.sleep(5)
    with src.open() as f:
        todo = [(n, r, b, name, k) for r, b, t, name, k in csv.reader(f) if t == "open"]
    stats = Counter()
    path = WORK / f"deep{n}"
    tmp = path.with_suffix(".tmp")
    with tmp.open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        for (_, r, b, _, _), result in zip(todo, pool.imap(deep, todo, chunksize=8), strict=True):
            w.writerow((r, b, *result))
            stats[result[0]] += 1
            if stats.total() % 2000 == 0:
                print(n, len(todo), stats, flush=True)
    tmp.replace(path)
    print(n, "complete", stats, flush=True)


if __name__ == "__main__":
    with Pool(3) as pool:
        for i in map(int, sys.argv[1:]):
            phase(i, pool)
