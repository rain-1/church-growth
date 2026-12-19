import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

from phases44 import WORK, shards


def refine(job):
    n, a, b, path = job
    out = WORK / f"refined{n}" / str(a)
    if not out.exists():
        tmp = out.with_suffix(".tmp")
        with tmp.open("wb") as f, path.open("rb") as src:
            subprocess.run(
                ["./scan44", str(n), str(a), str(b)],
                stdin=src,
                stdout=f,
                env=dict(os.environ, REFINE="1"),
                check=True,
            )
        assert tmp.stat().st_size == b - a
        tmp.replace(out)
    assert out.stat().st_size == b - a
    left = out.with_suffix(".terms")
    if not left.exists():
        tmp = left.with_suffix(".partial")
        with tmp.open("wb") as f, out.open("rb") as src:
            subprocess.run(
                ["./scan44", str(n), str(a), str(b)],
                stdin=src,
                stdout=f,
                env=dict(os.environ, REFINE="1", REDUCT="1"),
                check=True,
            )
        tmp.replace(left)
    count = out.read_bytes().count(0)
    assert left.read_bytes().count(b"\n") == count
    return count


def phase(n):
    (WORK / f"refined{n}").mkdir(exist_ok=True, parents=True)
    total = 0
    with ThreadPoolExecutor(5) as pool:
        for i, k in enumerate(pool.map(refine, shards(n)), 1):
            total += k
            if i % 16 == 0:
                print(n, i, total, flush=True)
    print(n, "complete", total, flush=True)


if __name__ == "__main__":
    for n in sys.argv[1:]:
        phase(int(n))
