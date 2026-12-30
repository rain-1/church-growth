"""Replay weighted stack proofs from the second pass in note 501."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from collections import Counter, defaultdict
import csv
import gzip
import io
import subprocess

from sweep501 import OUT, native, ranges, blc, residual495, screen37

EXE = native.WORK / "blocks505"
HEADER = ["rank", "policy", "flip", "cap", "tasks"]


def compile_cpp(wide=False):
    EXE.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["g++", "-O3", "-std=c++17", "path495.cpp", "-o", EXE,
                    *(["-DWIDE505"] if wide else [])], check=True)


def candidates(n, wide=False):
    if wide:
        with gzip.open(OUT/f"extra{n}.csv.gz", "rt") as f:
            for row in csv.DictReader(f):
                if row["method"] == "open":
                    yield int(row["rank"])
        return
    if n == 38:
        yield from residual495.ranks(n)
    else:
        with gzip.open(OUT/f"follow{n}.csv.gz", "rt") as f:
            for r in csv.DictReader(f):
                if r["method"] == "open":
                    yield int(r["rank"])


def terms(n, keys):
    for k in keys:
        s = ranges.program(n, k)
        t = blc.encode(screen37.simplify(blc.parse(s)))
        yield f"{k},{s},{t}\n"


def invoke(n, keys, lo, hi):
    data = "".join(terms(n, keys))
    result = subprocess.run([EXE, str(lo), str(hi)], input=data, capture_output=True,
                            check=True, text=True)
    for k, row in zip(keys, csv.reader(io.StringIO(result.stdout)), strict=True):
        rank, policy, flip, cap, work = map(int, row)
        if rank != k or (policy != -1 and not (lo <= policy < hi and flip in (0,1)
                                               and cap >= -1 and work > 0)):
            raise ValueError(row)
        if policy >= 0:
            yield k, (policy, flip, cap, work)


def archive(n, wide):
    return OUT/(("wide" if wide else "blocks")+f"{n}.csv.gz")


def bounds(n, wide):
    return (26,38 if n==38 else 32) if wide else (5,26)


def load(n, wide=False):
    lo, hi = bounds(n, wide)
    data = {}
    with gzip.open(archive(n, wide), "rt") as f:
        for row in csv.DictReader(f):
            k, p, flip, cap, work = (int(row[h]) for h in HEADER)
            if k in data or not lo <= p < hi:
                raise ValueError(row)
            data[k] = (p, flip, cap, work)
    return data


def run(n, discover, workers=1, wide=False):
    keys = list(candidates(n, wide))
    lo, hi = bounds(n, wide)
    if discover:
        def chunk(batch):
            return list(invoke(n, batch, lo, hi))
        with ThreadPoolExecutor(workers) as pool:
            batches = (keys[i:i+400] for i in range(0,len(keys),400))
            data = dict(pair for rows in pool.map(chunk, batches) for pair in rows)
        with (archive(n, wide).open("wb") as file,
              gzip.GzipFile("", "wb", fileobj=file, mtime=0) as out):
            out.write((",".join(HEADER)+"\n").encode())
            for k, v in data.items():
                out.write((",".join(map(str,(k,*v)))+"\n").encode())
    else:
        data = load(n, wide)
        if data.keys() - set(keys):
            raise ValueError("unexpected source")
        groups = defaultdict(list)
        for k, (p, *_) in data.items():
            groups[p].append(k)
        actual = {}
        for p, ks in groups.items():
            actual.update(invoke(n, ks, p, p+1))
        if actual != data:
            raise ValueError(n)
    print(n, len(keys), len(data), Counter(v[0] for v in data.values()),
          Counter(v[2] for v in data.values()), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sizes", type=int, nargs="*", default=[38,39,40,41])
    p.add_argument("--discover", action="store_true")
    p.add_argument("--jobs", type=int, default=2)
    p.add_argument("--wide", action="store_true")
    args = p.parse_args()
    if args.wide:
        EXE = native.WORK / "wide505"
    compile_cpp(args.wide)
    for n in args.sizes:
        run(n, args.discover, args.jobs, args.wide)
