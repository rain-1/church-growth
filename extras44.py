"""One more independent pass on holdouts, before publishing."""

import csv
import signal
import sys
from collections import Counter
from multiprocessing import Pool

import atlas
import blc
import clock44
import dag38
import lists44
import numerals
import powers40
import probes
import proof37
import ranges
import rank44
import tail_flow
from prove44 import WORK, stop
from publish44 import read


def test(item):
    n, r, b = item
    g = blc.parse(b)
    if k := clock44.witness(g):
        return "no", "nondivisor", k
    rule = rank44.decide(g) or lists44.decide(g)
    f = blc.parse(ranges.program(n, int(r)))
    good = True
    for i in [0, 1]:
        c = numerals.concrete(f, i, 250)
        if c is False:
            return "no", "raw-shape", i
        if c is None:
            good = False
    if rule and good:
        return "yes", rule, 2
    signal.signal(signal.SIGVTALRM, stop)
    signal.setitimer(signal.ITIMER_VIRTUAL, 0.012)
    try:
        if not good:
            for i in (0, 1, 2, 3, 4, 5):
                if numerals.concrete(f, i, 128) is False:
                    return "no", "raw-shape", i
                if i < 2 and tail_flow.analyze((f, atlas.numeral(i)), 1, 2200, 1):
                    return "no", "full-flow", i
            return
        if powers40.evaluate(g):
            return "yes", "powers", 2
        if probes.infer(g):
            return "yes", "observations", 2
        if f != g and numerals.proof(f, 2):
            return "yes", "raw-reduction", 2
        if p := proof37.infer(g):
            return p[:3]
        for k in (3, 5, 7, 8, 9, 10, 11, 12, 14, 17, 20, 26, 38, 62):
            if dag38.classify(g, k, 64) == "-":
                return "no", "dag64", k
    finally:
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)


def extra(item):
    try:
        return test(item)
    except (TimeoutError, RecursionError, OverflowError):
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)


def phase(n, pool):
    decisions = read(n)
    todo = [(n, r, b) for b, (r, t, *_) in decisions.items() if t == "open"]
    stats = Counter()
    path = WORK / f"extra{n}"
    tmp = path.with_suffix(".tmp")
    with tmp.open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        for (_, r, b), v in zip(todo, pool.imap(extra, todo, chunksize=20), strict=True):
            if v:
                w.writerow((r, b, *v))
                stats[v[1]] += 1
    tmp.replace(path)
    print(n, len(todo), stats, flush=True)


if __name__ == "__main__":
    with Pool(5) as pool:
        for i in map(int, sys.argv[1:]):
            phase(i, pool)
