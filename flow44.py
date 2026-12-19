"""Apply the word test to all remaining uncertain applications."""

import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

from phases44 import WORK, shards


def apply(job):
    n, a, b, _ = job
    src = WORK / f"refined{n}" / str(a)
    out = WORK / f"flow{n}" / str(a)
    if not out.exists():
        tmp = out.with_suffix(".tmp")
        with tmp.open("wb") as f, src.open("rb") as raw:
            subprocess.run(
                ["./scan44", str(n), str(a), str(b)],
                stdin=raw,
                stdout=f,
                env=dict(os.environ, REFINE="1", FLOW="1"),
                check=True,
            )
        assert tmp.stat().st_size == b - a
        tmp.replace(out)
    assert out.stat().st_size == b - a
    return out.read_bytes().count(0)


def pending(n):
    for _, a, b, _ in shards(n):
        data = (WORK / f"flow{n}" / str(a)).read_bytes()
        assert len(data) == b - a
        with (WORK / f"refined{n}" / f"{a}.terms").open() as f:
            for line in f:
                r, bits = line.split()
                if not data[int(r) - a]:
                    yield int(r), bits


def phase(n):
    (WORK / f"flow{n}").mkdir(exist_ok=True, parents=True)
    with ThreadPoolExecutor(5) as pool:
        count = sum(pool.map(apply, shards(n)))
    print(n, count, flush=True)


if __name__ == "__main__":
    for n in sys.argv[1:]:
        phase(int(n))
