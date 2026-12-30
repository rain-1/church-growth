"""Replay the two uniform tests on the unrouted interval. See report 495."""
import argparse
from collections import Counter
import csv
import gzip
import hashlib
from pathlib import Path
import subprocess

from unknown495 import WORK
from wild_scan import OUT as WILD

OUT = Path("results/unrouted")
EXE = WORK / "portfolio"
LABELS = ["widen_miss", "widen_zero", "widen_bound", "path_miss", "path_zero",
          "path_positive_cap", "open"]
HEADER = ["bits","programs",*LABELS,"sha256"]


def compile_cpp():
    WORK.mkdir(exist_ok=True, parents=True)
    subprocess.run(["g++", "-O3", "-std=c++17", "-DPORTFOLIO", "path495.cpp",
                    "-o", EXE], check=True)


def path(n,deep):
    return WORK/f"{'deep' if deep else 'proof'}{n}.csv.gz"


def scan(n,deep=False):
    params = ["0","5","3"] if deep else ["0","2","2"]
    dest = path(n, deep)
    with dest.with_suffix(".tmp").open("wb") as stream:
        with subprocess.Popen(["gzip","-dc",WORK/f"{n}.csv.gz"],stdout=subprocess.PIPE) as src:
            with subprocess.Popen([EXE,*params],stdin=src.stdout,stdout=subprocess.PIPE) as run:
                src.stdout.close()
                subprocess.run(["gzip","-1n"],stdin=run.stdout,stdout=stream,check=True)
                if run.wait() or src.wait():
                    raise RuntimeError(n)
    Path(stream.name).replace(dest)


def summarize(n,deep=False):
    with (WILD/"summary.csv").open() as f:
        row=next(r for r in csv.DictReader(f) if int(r["bits"])==n)
    expected=int(row["unrouted"])
    counts=Counter()
    prev=-1
    h=hashlib.sha256()
    with gzip.open(path(n,deep),"rb") as f:
        for line in f:
            h.update(line)
            rank,method,flip,cap,states = line.split(b",")
            k=int(rank)
            if k<=prev:
                raise ValueError(k)
            prev=k
            if method in (b"-4",b"-3",b"-2",b"-1"):
                label={b"-4":0,b"-3":1,b"-2":2,b"-1":6}[method]
                if (flip,cap,states)!=(b"0",b"-2",b"0\n"):
                    raise ValueError(line)
            else:
                if not (0<=int(method)<(5 if deep else 2) and flip in (b"0",b"1")
                        and 0<int(states)<=900 and int(cap)>=-1):
                    raise ValueError(line)
                label=3 if cap==b"-1" else 4 if cap==b"0" else 5
            counts[label]+=1
    if sum(counts.values())!=expected or prev>=int(row["programs"]):
        raise ValueError((n,counts))
    return list(map(str,[n,expected,*(counts[j] for j in range(7)),h.hexdigest()]))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sizes",type=int,nargs="*",default=list(range(38,47)))
    p.add_argument("--scan",action="store_true",help="recompute the native verdicts")
    p.add_argument("--deep",action="store_true",help="also run deeper policies on size 38")
    p.add_argument("--write",action="store_true",help="write count files in work/unknown")
    args=p.parse_args()
    if args.scan:
        compile_cpp()
    for n in args.sizes:
        for deep in range(2 if n==38 and args.deep else 1):
            if args.scan:
                scan(n,deep)
            result=summarize(n,deep)
            print(*result,flush=True)
            if args.write:
                path(n,deep).with_suffix(".stats").write_text(",".join(result)+"\n")
            else:
                with (OUT/("deep.csv" if deep else "summary.csv")).open() as f:
                    if next(r for r in csv.reader(f) if r[0]==str(n))!=result:
                        raise ValueError(n)


if __name__=="__main__":
    main()
