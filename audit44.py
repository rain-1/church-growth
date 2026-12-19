"""Cross-check native enumeration and verdicts against the older Python ledger."""

import gzip
import os
import re
import subprocess
from collections import Counter

from census40 import out, rows
from phases44 import WORK, shards


def native(n, a, b):
    cmd = ["./scan44", str(n), str(a), str(b)]
    raw = subprocess.check_output(cmd)
    assert len(raw) == b - a
    for extra in ({}, {"FLOW": "1"}):
        raw = subprocess.check_output(cmd, input=raw, env=dict(os.environ, REFINE="1", **extra))
        assert len(raw) == b - a
    return raw


def compare40():
    old = bytearray(256)
    folder = out(40)
    for i, t, r, k, c in list(rows(folder / "labels.csv"))[1:]:
        old[int(i)] = {"no": 1, "yes": 2, "open": 3}[t]
    new = bytes(0 if i == 0 else 2 if i in (9, 10) else 1 for i in range(256))
    stats = Counter()
    with gzip.open(folder / "strict.bin.gz", "rb") as f:
        for n, a, b, _ in shards(40):
            before = f.read(b - a).translate(old)
            after = native(n, a, b).translate(new)
            for x, y in [(1, 2), (2, 1)]:
                for m in re.finditer(bytes([x]) + b"+", after):
                    assert y not in before[m.start() : m.end()], (a, m.start())
            for i in range(3):
                stats[i] += after.count(i)
        assert not f.read(1)
    print(stats, flush=True)


def repeat(job):
    n, a, b, _ = job
    data = native(n, a, b)
    assert data == (WORK / f"flow{n}" / str(a)).read_bytes(), (n, a)
    return len(data)


def replay():
    from concurrent.futures import ThreadPoolExecutor

    with ThreadPoolExecutor(4) as pool:
        for n in range(41, 45):
            print("replayed", n, sum(pool.map(repeat, shards(n))), flush=True)


def check_rejections():
    """Replay the last search without timers. Check the actual stored witness."""
    import csv

    import atlas
    import blc
    import head36
    import tail_flow

    for n in range(41, 45):
        counts = Counter()
        with gzip.open(out(n) / "proofs.csv.gz", "rt") as stream:
            for row in csv.DictReader(stream):
                if row["phase"] != "later":
                    continue
                f = blc.parse(row["reduct"])
                t = (f, atlas.numeral(int(row["input"])))
                rule = row["proof"]
                assert row["always"] == "no" and rule in ("later-pump", "later-flow")
                if rule == "later-pump":
                    assert head36.pump(t, 35), row
                else:
                    assert tail_flow.analyze(t, 2, 1100, 1), row
                counts[rule] += 1
        print(n, counts, flush=True)


if __name__ == "__main__":
    import sys

    assert __debug__
    if "--replay" in sys.argv:
        replay()
    elif "--proofs" in sys.argv:
        check_rejections()
    else:
        compare40()
