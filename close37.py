"""Replayable tail exclusions for the last three sizes. See report 302."""
import argparse
from collections import Counter
import csv
from multiprocessing import Pool
import signal
import time

import blc
import dag38
import reject33
from blocks_bound import eta
from frontier37 import contract, lookup
from partial37 import OUT, simple, shorter, stop
from screen37 import bound, simplify
from tier35 import reduce_pass


def forms(f):
    t = contract(f)
    u = simplify(f)
    return list(dict.fromkeys((f, t, u, eta(f), eta(u), eta(t), reduce_pass(f))))


def further(f):
    ts = forms(f)
    for i, t in enumerate(ts):
        if i and (why := lookup(t)) != "?":
            return f"lookup-{i}-{why}"
        if i and (shorter(t) or bound(t) != "open" or simple(t)):
            return f"short-{i}"
    # A different proof is allowed for each residue.
    for cap, mod in ((6, 2), (12, 12)):
        cert = []
        for n in range(cap, cap+mod):
            for i, t in enumerate(ts):
                for mode in (8, 6, 4, 5, 3, 0, 1, 2):
                    if dag38.classify(t, n, cap, mod, 1500, mode) in ("-", "div"):
                        cert.append(f"{i}.{mode}")
                        break
                else:
                    continue
                break
            else:
                break
        if len(cert) == mod:
            return f"dag-{cap}-" + "/".join(cert)
    for k, m, mode in ((1, 5, 1), (2, 5, 0), (3, 5, 1), (4, 4, 0), (4, 4, 1),
                       (5, 6, 1), (5, 6, 0), (6, 6, 1)):
        for i, t in enumerate(ts):
            if why := reject33.flow(t, k, m, 12000, mode):
                return f"flow-{i}-{k}-{m}-{mode}-{why}"
    return "?"


def record(row):
    f = blc.parse(row["program"])
    signal.signal(signal.SIGPROF, stop)
    signal.setitimer(signal.ITIMER_PROF, 1.5)
    try:
        try:
            proof = further(f)
        except (RecursionError, OverflowError, TimeoutError):
            proof = "resource"
        if proof not in ("?", "resource"):
            row["bound"] = "low"
    finally:
        signal.setitimer(signal.ITIMER_PROF, 0)
    return dict(row, extra=proof)


def run(n, workers):
    start = time.monotonic()
    with (OUT / f"rivals{n}.csv").open() as src:
        rows = [r for r in csv.DictReader(src) if r["bound"] != "low"]
    path = OUT / f"extra{n}.csv"
    seen = Counter()
    with Pool(workers, maxtasksperchild=70) as pool, path.with_suffix(".tmp").open("w", newline="") as out:
        w = csv.DictWriter(out, fieldnames=[*rows[0], "extra"], lineterminator="\n")
        w.writeheader()
        for row in pool.imap(record, rows):
            w.writerow(row)
            seen[row["extra"].split("-")[0]] += 1
        print(n, seen, round(time.monotonic()-start), flush=True)
    path.with_suffix(".tmp").replace(path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs="*", default=[35, 36, 37])
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    for n in args.sizes:
        run(n, args.jobs)
