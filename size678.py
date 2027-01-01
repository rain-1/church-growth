"""Exact 33-bit full-size census. Run from repository root."""
from collections import Counter
import csv
import gzip
from multiprocessing import Pool
from pathlib import Path
import sys

import blc
import positive
from tier35 import simplify
import size652

OUT = Path("results/size678")
ARCHIVE = Path("results/34/strict.csv.gz")


def decide(b):
    t = blc.parse(b)
    if blc.encode(t) != b:
        raise ValueError(b)
    g = simplify(t)
    if positive.affine(g):
        return "primitive", "affine"
    if isinstance(g, tuple) and len(g) == 1 and 0 not in positive.free(g[0]):
        if normal(g):
            return "primitive", "constant"
    k, method, u = size652.classify(b)
    if k == "primitive":
        return k, method
    return k, method, blc.encode(u)


def normal(t):
    if isinstance(t, int):
        return True
    if len(t) == 1:
        return normal(t[0])
    return not (isinstance(t[0], tuple) and len(t[0]) == 1) and normal(t[0]) and normal(t[1])


def sources():
    out = {}
    with gzip.open(ARCHIVE, "rt") as s:
        for r in csv.DictReader(s):
            b = r["program"]
            if len(b) == 34:
                break
            if len(b) != 33 or b in out or r["always"] not in ("yes", "no"):
                raise ValueError(b)
            out[b] = r["always"]
    if len(out) != blc.count("bits", 33):
        raise ValueError(len(out))
    return out


def main(workers):
    data = sources()
    print("Exact 33:", len(data), flush=True)
    OUT.mkdir(parents=True, exist_ok=True)
    counts = Counter()
    with Pool(workers, maxtasksperchild=250) as pool, (OUT/"frontier.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow("program,strict,result,method,representative".split(","))
        for j, (b, (k, method, *rest)) in enumerate(zip(data, pool.imap(decide, data, 512)), 1):
            counts[k,method] += 1
            if rest:
                w.writerow([b, data[b], k, method, *rest])
            if j % 100000 == 0:
                print(j, counts["open","unknown"], flush=True)
                f.flush()
    if j != len(data):
        raise ValueError(j)
    size652.write(OUT,"methods","result,method,count",((*k,v) for k,v in sorted(counts.items())))
    print(sorted(counts.items()))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 4)
