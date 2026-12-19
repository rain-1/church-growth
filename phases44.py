"""Resumable rank shards for the native Church census."""

import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import ranges

WORK = Path("work")
BLOCK = 1 << 22


def shards(n):
    total = ranges.size(n)
    for a in range(0, total, BLOCK):
        yield n, a, min(total, a + BLOCK), WORK / f"native{n}" / str(a)


def scan(job):
    n, a, b, path = job
    if not path.exists():
        tmp = path.with_suffix(".tmp")
        with tmp.open("wb") as f:
            subprocess.run(["./scan44", str(n), str(a), str(b)], stdout=f, check=True)
        assert tmp.stat().st_size == b - a
        tmp.replace(path)
    assert path.stat().st_size == b - a
    return path.read_bytes().count(0)


def phase(n):
    (WORK / f"native{n}").mkdir(exist_ok=True, parents=True)
    total = 0
    with ThreadPoolExecutor(5) as pool:
        for i, k in enumerate(pool.map(scan, shards(n)), 1):
            total += k
            if i % 16 == 0:
                print(n, i * BLOCK, total, flush=True)
    print(n, "complete", ranges.size(n), total, flush=True)


if __name__ == "__main__":
    for n in sys.argv[1:]:
        phase(int(n))
