"""Final automatic search on the representative of each shared reduct."""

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
import lists44
import numerals
import observe40
import powers40
import probes
import proof37
import ranges
import stack40
import tail_flow
from prove44 import WORK, stop


def solve(item):
    try:
        return attempt(item)
    except TimeoutError:
        # A timer can fire while Python is disarming it.
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)
        return "open", "budget", ""


def attempt(item):
    n, r, b, rule, k = item
    g = blc.parse(b)
    f = blc.parse(ranges.program(n, int(r)))
    signal.signal(signal.SIGVTALRM, stop)
    signal.setitimer(signal.ITIMER_VIRTUAL, 0.032)
    try:
        # Retry the original syntax. Avoid expanding the operator into itself.
        if rule in ("head", "budget"):
            known = True
            for i in range(3):
                c = dag38.classify(f, i)
                if c == "-":
                    return "no", "raw-dag", i
                if i < 2 and c != "+" and numerals.concrete(f, i, 250) is not True:
                    known = False
            if not known:
                for i in range(3, 6):
                    if numerals.concrete(f, i, 200) is False:
                        return "no", "raw-shape", i
                if rule == "head":
                    for mode in (1, 0):
                        if tail_flow.analyze((f, atlas.numeral(int(k))), 2, 2500, mode):
                            return "no", "full-flow", k
                return "open", "head", ""
            if p := dag38.decide(f):
                return p[0], "raw-" + p[1], p[2]
            if numerals.proof(f, 2):
                return "yes", "raw-reduction", 2
        if p := lists44.decide(g) or balance40.decide(g) or families40.decide(g):
            return "yes", p, 2
        if p := dag38.decide(g):
            return p[:3]
        if probes.infer(g):
            return "yes", "observations", 2
        if powers40.evaluate(g):
            return "yes", "powers", 2
        if p := families38.decide(g):
            return p[:3]
        good = True
        for i in range(2, 8):
            c = dag38.classify(g, i, 24)
            if c == "-":
                return "no", "dag24", i
            if c != "+" and numerals.concrete(g, i, 500) is not True:
                good = False
                break
        if good:
            if stack40.prove(g):
                return "yes", "stack", 8
            if observe40.prove(g):
                return "yes", "automaton", 8
        if powers40.evaluate(g, deep=True):
            return "yes", "nested-powers", 2
        if p := proof37.infer(g):
            return p[:3]
        if f != g and (p := dag38.decide(f)):
            return p[0], "raw-" + p[1], p[2]
        return "open", "tail", ""
    except (TimeoutError, RecursionError, OverflowError):
        return "open", "budget", ""
    finally:
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)


def phase(n, pool):
    src = WORK / f"quick{n}"
    while not src.exists():
        time.sleep(2)
    with src.open() as f:
        todo = {r: (n, r, b, name, k) for r, b, t, name, k in csv.reader(f) if t == "open"}
    if n <= 42:
        src = WORK / f"deep{n}"
        while not src.exists():
            time.sleep(2)
        with src.open() as f:
            for r, b, t, name, k in csv.reader(f):
                if t != "open":
                    del todo[r]
    stats = Counter()
    path = WORK / f"finish{n}"
    tmp = path.with_suffix(".tmp")
    if tmp.exists():
        with tmp.open() as checkpoint:
            for r, b, t, rule, k in csv.reader(checkpoint):
                assert todo.pop(r)[2] == b
                stats[t] += 1
    with tmp.open("a") as f:
        w = csv.writer(f, lineterminator="\n")
        for (_, r, b, _, _), result in zip(
            todo.values(), pool.imap(solve, todo.values(), chunksize=12), strict=True
        ):
            w.writerow((r, b, *result))
            stats[result[0]] += 1
            if stats.total() % 5000 == 0:
                print(n, len(todo), stats, flush=True)
    tmp.replace(path)
    print(n, "complete", stats, flush=True)


if __name__ == "__main__":
    with Pool(5) as pool:
        for i in map(int, sys.argv[1:]):
            phase(i, pool)
