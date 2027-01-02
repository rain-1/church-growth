"""Every lambda m. m step m with arbitrary step in scope of m. Report 683."""
from collections import Counter
import csv
from multiprocessing import Pool
from pathlib import Path
import sys

import blc
import ranges
import size678

OUT = Path("results/size683")


def source(step):
    return (((0, step), 0),)


def jobs(n):
    for step in blc.generate("bits", n-10, 1):
        yield blc.encode(source(step))


def stage_one(n, pool):
    counts = Counter()
    with (OUT/f"stage{n}.csv").open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["program","rank"])
        for b, answer in zip(jobs(n), pool.imap(size678.decide, jobs(n), 128), strict=True):
            result, method, *_ = answer
            counts[result,method] += 1
            if result == "open":
                writer.writerow((b,ranges.rank(b)))
            elif result not in ("primitive", "omega-twice"):
                raise ValueError((b,answer))
    if sum(counts.values()) != blc.count("bits", n-10, 1):
        raise ValueError(n)
    size678.size652.write(OUT,f"methods{n}","result,method,count",
                          ((*k,v) for k,v in sorted(counts.items())))
    print(n,sum(counts.values()),counts["open","unknown"],flush=True)


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True, parents=True)
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4, maxtasksperchild=250) as pool:
        for n in range(35,41):
            stage_one(n,pool)
