"""Route the survivors of wild_scan.py. See report 489."""
import argparse
import csv
import gzip
import subprocess
from concurrent.futures import ThreadPoolExecutor

from wild_scan import chunks, path, WORK, OUT

BINARY = WORK/"mine"
HEADER = "rank,code,program,reduct,plain,even,odd\n"


def route(task):
    tmp = path(task).with_suffix(".arrows")
    with tmp.open("wb") as out:
        with subprocess.Popen(["gzip", "-dc", path(task)], stdout=subprocess.PIPE) as p:
            r = subprocess.run([BINARY], stdin=p.stdout, stdout=out,
                               stderr=subprocess.PIPE, check=True)
            if p.wait():
                raise RuntimeError(task)
    return list(map(int, r.stderr.decode().strip().split(","))), tmp


def run(sizes, jobs):
    subprocess.run(["g++", "-O3", "-std=c++17", "wild_mine.cpp", "-o", BINARY], check=True)
    with ThreadPoolExecutor(jobs) as pool:
        for n in sizes:
            with (OUT/f"scan{n}.csv").open() as f:
                ranges = [list(map(int, r)) for r in list(csv.reader(f))[1:]]
            hist = [0]*6
            tmp = WORK/f"orders{n}.csv.gz"
            with tmp.open("wb") as f, gzip.GzipFile("", "wb", fileobj=f, mtime=0) as out:
                out.write(HEADER.encode())
                for task, r, (stats, partial) in zip(chunks(n), ranges,
                                                    pool.map(route, chunks(n)), strict=True):
                    if tuple(r[:3])!=task or r[3]!=sum(stats):
                        raise ValueError((task, r, stats))
                    hist = [x+y for x, y in zip(hist, stats, strict=True)]
                    data = partial.read_bytes()
                    if data.count(b"\n") != sum(stats[-2:]):
                        raise ValueError(task)
                    out.write(data)
                    partial.unlink()
            tmp.replace(OUT/f"orders{n}.csv.gz")
            with (OUT/f"routes{n}.csv").open("w") as out:
                print("bits,shorter,unrouted,numeral,map,transformer,higher", file=out)
                print(n, *hist, sep=",", file=out)
            print(n, hist, flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sizes", type=int, nargs="*", default=list(range(38,45)))
    p.add_argument("--jobs", type=int, default=1)
    args=p.parse_args()
    run(args.sizes, args.jobs)
