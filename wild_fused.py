"""Single pass, same scan and routing with no bulky intermediate archive."""
import argparse
import csv
import gzip
from concurrent.futures import ThreadPoolExecutor
import subprocess

from wild_scan import chunks, WORK, OUT
from wild_mine import HEADER

BINARY=WORK/"fused"


def scan(task):
    p = subprocess.run([BINARY, *map(str, task)], capture_output=True, check=True)
    stats = tuple(map(int, p.stderr.decode().strip().split(",")))
    if (stats[:3] != task or len(stats) != 13 or sum(stats[3:7]) != task[2]-task[1]
            or sum(stats[7:]) != stats[3] or p.stdout.count(b"\n") != sum(stats[-2:])):
        raise ValueError(stats)
    return stats, p.stdout


def run(sizes, jobs, check=False):
    WORK.mkdir(exist_ok=True, parents=True)
    OUT.mkdir(exist_ok=True, parents=True)
    subprocess.run(["g++", "-O3", "-std=c++17", "-DWILD_FUSED", "wild44.cpp",
                    "-o", BINARY], check=True)
    with ThreadPoolExecutor(jobs) as pool:
        for n in sizes:
            orig = WORK/f"scan{n}.csv"
            archive = WORK/f"orders{n}.csv.gz"
            hist = [0]*6
            with orig.open("w") as src, archive.open("wb") as f, \
                    gzip.GzipFile("", "wb", fileobj=f, mtime=0) as out:
                w = csv.writer(src, lineterminator="\n")
                w.writerow(["bits", "start", "stop", "pass", "binder", "bounded", "miss"])
                out.write(HEADER.encode())
                for i,(r,data) in enumerate(pool.map(scan,chunks(n))):
                    w.writerow(r[:7])
                    hist = [x+y for x,y in zip(hist,r[7:],strict=True)]
                    out.write(data)
                    if i%20==0:
                        print(n, r[2], hist, flush=True)
            routes = WORK/f"routes{n}.csv"
            with routes.open("w") as out:
                print("bits,shorter,unrouted,numeral,map,transformer,higher", file=out)
                print(n, *hist, sep=",", file=out)
            for tmp in (orig,archive,routes):
                dest=OUT/tmp.name
                if not check:
                    tmp.replace(dest)
                elif tmp.suffix==".gz":
                    if gzip.decompress(tmp.read_bytes())!=gzip.decompress(dest.read_bytes()):
                        raise ValueError(tmp.name)
                elif tmp.read_bytes()!=dest.read_bytes():
                    raise ValueError(tmp.name)
            print(n, hist, flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sizes", type=int, nargs="*", default=list(range(38,47)))
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--check", action="store_true")
    args=p.parse_args()
    run(args.sizes, args.jobs, args.check)
