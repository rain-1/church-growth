"""Look past the first difficult input for a short head divergence proof."""

import csv
import signal
import sys
from collections import Counter
from multiprocessing import Pool

import atlas
import blc
import head36
import numerals
import tail_flow
from prove44 import WORK, stop
from publish44 import read


def search(bits):
    f = blc.parse(bits)
    signal.signal(signal.SIGVTALRM, stop)
    try:
        # Keep each input independent so an expensive computation at two
        # cannot hide a short loop at three.
        for n in (2, 3, 4, 5, 0, 1, 6, 7):
            if numerals.concrete(f, n, 350) is not None:
                continue
            t = f, atlas.numeral(n)
            signal.setitimer(signal.ITIMER_VIRTUAL, 0.007)
            try:
                if head36.pump(t, 35):
                    return "no", "later-pump", str(n)
                if tail_flow.analyze(t, 2, 1100, 1):
                    return "no", "later-flow", str(n)
            except (TimeoutError, RecursionError, OverflowError):
                pass
            finally:
                signal.setitimer(signal.ITIMER_VIRTUAL, 0)
    except (TimeoutError, RecursionError, OverflowError):
        signal.setitimer(signal.ITIMER_VIRTUAL, 0)


def phase(n, pool):
    todo = {b: r for b, (r, t, *_) in read(n, extra=True).items() if t == "open"}
    path = WORK / f"later{n}"
    tmp = path.with_suffix(".tmp")
    stats = Counter()
    with tmp.open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        for (b, r), result in zip(todo.items(), pool.imap(search, todo, chunksize=8), strict=True):
            if result:
                w.writerow((r, b, *result))
                stats[result[1]] += 1
    tmp.replace(path)
    print(n, len(todo), stats, flush=True)


if __name__ == "__main__":
    with Pool(5) as pool:
        for i in map(int, sys.argv[1:]):
            phase(i, pool)
