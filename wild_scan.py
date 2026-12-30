"""Exhaustive all-source growth screen. See note 489. Intermediate files in work/."""
import argparse
import csv
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess

from ranges import size

OUT = Path("results/wild")
WORK = Path("work/wild")
BINARY = WORK/"wild44"
STEP = 8_000_000


def compile_cpp():
    WORK.mkdir(exist_ok=True, parents=True)
    subprocess.run(["g++", "-O3", "-std=c++17", "wild44.cpp", "-o", BINARY], check=True)


def path(task):
    n, a, b = task
    return WORK/f"{n}-{a:010d}-{b:010d}.gz"


def chunks(n):
    for a in range(0, size(n), STEP):
        yield (n, a, min(a + STEP, size(n)))


def scan(task):
    dest = path(task)
    tmp = dest.with_suffix(".tmp")
    with tmp.open("wb") as out:
        with subprocess.Popen([BINARY, *map(str, task)], stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as p:
            subprocess.run(["gzip", "-n1"], stdin=p.stdout, stdout=out, check=True)
            data = p.stderr.read().decode()
            if p.wait():
                raise RuntimeError((task, data))
    stats = tuple(map(int, data.strip().split(",")))
    if stats[:3] != task or len(stats) != 7 or sum(stats[3:]) != task[2]-task[1]:
        raise ValueError(stats)
    tmp.replace(dest)
    return stats


def run(sizes, jobs):
    compile_cpp()
    OUT.mkdir(exist_ok=True, parents=True)
    with ThreadPoolExecutor(jobs) as pool:
        for n in sizes:
            tmp = WORK/f"{n}.csv"
            counts = [0]*4
            with tmp.open("w") as out:
                w = csv.writer(out, lineterminator="\n")
                w.writerow(["bits", "start", "stop", "pass", "binder", "bounded", "miss"])
                for row in pool.map(scan, chunks(n)):
                    w.writerow(row)
                    counts = [x+y for x, y in zip(counts, row[3:], strict=True)]
                    if row[2] == size(n) or row[2] % (STEP*10) == 0:
                        print(n, row[2], counts, flush=True)
            tmp.replace(OUT/f"scan{n}.csv")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sizes", type=int, nargs="*", default=list(range(38,45)))
    p.add_argument("--jobs", type=int, default=1)
    args = p.parse_args()
    run(args.sizes, args.jobs)
