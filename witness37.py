"""Independent counterexamples to totality. A point failure gives no growth bound."""
import argparse
import csv
from functools import cache
from multiprocessing import Pool
import signal

import blc
import head36
import head_models
import reject33
from atlas import numeral
from partial37 import OUT, stop
from tier35 import simplify


def later(f, early=False):
    pending = []
    order = (7, 8, 9, 10, 11, 12, 14, 16, 2, 3, 4, 5, 6, 1, 0)
    for n in ((2, 3, 4, 5, 6, 1, 0) if early else order):
        status = reject33.graph(f, n, 7000)
        if status in ("head", "full"):
            return f"large-graph-{status}@{n}"
        if status is None:
            pending.append(n)
    for n in pending:
        t = f, numeral(n)
        if early:
            for k, m in ((3, 1), (2, 3), (4, 3)):
                if reject33.no_normal(t, k, m, limit=12000):
                    return f"late-nf-{k}-{m}@{n}"
            continue
        if head36.pump(t, limit=200):
            return f"pump-200@{n}"
        for j, u in enumerate((t, simplify(t))):
            for k, m in ((2, 3), (3, 3), (3, 1)):
                if head_models.analyze(u, k, 5000, m):
                    return f"late-flow-{j}-{k}-{m}@{n}"
        for k, m in ((3, 1), (2, 3), (4, 3)):
            if reject33.no_normal(t, k, m, limit=12000):
                return f"late-nf-{k}-{m}@{n}"


def search(task):
    bits, early = task
    signal.signal(signal.SIGPROF, stop)
    signal.setitimer(signal.ITIMER_PROF, 0.24 if early else 1.0)
    try:
        try:
            return later(blc.parse(bits), early)
        except (RecursionError, OverflowError, TimeoutError):
            return None
    finally:
        signal.setitimer(signal.ITIMER_PROF, 0)


def replay(bits, label):
    """Check a larger-search witness without the discovery time limit."""
    f = blc.parse(bits)
    why, point = label.split("@")
    n = int(point)
    if n < 0 or n > 16:
        return False
    if why in ("large-graph-head", "large-graph-full"):
        return reject33.graph(f, n, 7000) == why.split("-")[-1]
    t = f, numeral(n)
    if why == "pump-200":
        return bool(head36.pump(t, limit=200))
    if why.startswith("late-flow-"):
        j, k, m = map(int, why.split("-")[2:])
        return bool(head_models.analyze((t, simplify(t))[j], k, 5000, m))
    if why.startswith("late-nf-"):
        k, m = map(int, why.split("-")[2:])
        return reject33.no_normal(t, k, m, limit=12000)
    return False


FILE = OUT / "witness.csv"


@cache
def saved():
    evidence = {}
    if FILE.exists():
        with FILE.open() as src:
            for r in csv.DictReader(src):
                b, proof = r["program"], r["exclusion"]
                if b in evidence or not replay(b, proof):
                    raise ValueError(r)
                evidence[b] = proof
    return evidence


def run(jobs):
    candidates = {}
    for n in (35, 36, 37):
        with (OUT / f"extra{n}.csv").open() as src:
            for r in csv.DictReader(src):
                if not r["exclusion"] and r["bound"] in ("?", "wide"):
                    candidates[r["program"]] = (n, r["rank"])
    evidence = saved().copy()
    with Pool(jobs) as pool:
        for early in (True, False):
            tasks = [(b, early) for b in candidates if b not in evidence]
            for (b, _), proof in zip(tasks, pool.imap(search, tasks), strict=True):
                if proof:
                    if not replay(b, proof):
                        raise ValueError((b, proof))
                    evidence[b] = proof
            print("early" if early else "both", len(evidence), flush=True)
    with FILE.with_suffix(".tmp").open("w", newline="") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(["bits", "rank", "program", "exclusion"])
        for b, (n, k) in candidates.items():
            if b in evidence:
                w.writerow([n, k, b, evidence[b]])
    FILE.with_suffix(".tmp").replace(FILE)
    saved.cache_clear()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    run(parser.parse_args().jobs)
