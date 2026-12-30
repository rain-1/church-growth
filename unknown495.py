"""Reproduce the unexplained stream of report 489, ordered by BLC rank."""
import argparse
import csv
import gzip
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess

from wild_scan import chunks, OUT

WORK = Path("work/unknown")
EXE = WORK / "unrouted"
HEADER = b"rank,program,reduct\n"


def get(job):
    task, expected = job
    r = subprocess.run([EXE, *map(str, task)], capture_output=True, check=True)
    stats = tuple(map(int, r.stderr.decode().strip().split(",")))
    if (stats[:7] != expected or stats[:3] != task or len(stats) != 13
            or sum(stats[7:]) != stats[3] or r.stdout.count(b"\n") != stats[8]):
        raise ValueError(stats)
    return stats[7:], r.stdout


def run(sizes, jobs):
    WORK.mkdir(exist_ok=True, parents=True)
    subprocess.run(["g++", "-O3", "-std=c++17", "-DWILD_FUSED", "-DWILD_UNKNOWN",
                    "wild44.cpp", "-o", EXE], check=True)
    with ThreadPoolExecutor(jobs) as pool:
        for n in sizes:
            tmp = WORK / f"{n}.tmp"
            with (OUT/f"scan{n}.csv").open() as f:
                rows = [tuple(map(int, row)) for row in list(csv.reader(f))[1:]]
            hist = [0]*6
            with tmp.open("wb") as file, gzip.GzipFile("", "wb", fileobj=file,
                                                       mtime=0, compresslevel=1) as out:
                out.write(HEADER)
                for i,(stats,data) in enumerate(pool.map(get,zip(chunks(n),rows,strict=True))):
                    hist = [a+b for a,b in zip(hist,stats,strict=True)]
                    out.write(data)
                    if i%50 == 0:
                        print(n, i, hist[1], flush=True)
            with (OUT/f"routes{n}.csv").open() as f:
                _, expected = csv.reader(f)
                if [n,*hist] != list(map(int,expected)):
                    raise ValueError(hist)
            tmp.replace(WORK/f"{n}.csv.gz")
            print(n, "done", hist, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sizes", type=int, nargs="*", default=list(range(38,47)))
    p.add_argument("--jobs", type=int, default=2)
    args = p.parse_args()
    run(args.sizes, args.jobs)
