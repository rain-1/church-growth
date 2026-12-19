"""Publish a complete byte array, a shared proof ledger and every unresolved rank."""

import csv
import gzip
import io
import sys
import time
import zlib
from collections import Counter

import blc
import ranges
import tier35
from census40 import out, rows
from continue40 import write
from phases44 import WORK, shards

NATIVE = {
    0: ("open", "unresolved", ""),
    **{1 + i: ("no", "native-shape", i) for i in range(8)},
    9: ("yes", "native-direct", 2),
    10: ("yes", "native-reduction", 2),
    **{11 + i: ("no", "native-pump", i) for i in range(8)},
    **{19 + i: ("no", "word-flow", i) for i in range(8)},
}


def previous():
    d = {}
    for n in range(35, 41):
        for row in list(rows(out(n) / "resolutions.csv"))[1:]:
            b, t, _, k, _ = row[-5:]
            if t == "open":
                continue
            g = blc.encode(tier35.simplify(blc.parse(b)))
            assert d.setdefault(g, (t, k, b))[0] == t
    return d


def read(n, extra=False, later=False):
    decisions = {}
    paths = ["quick", "deep", "finish"] if n <= 42 else ["quick", "finish"]
    if extra:
        paths.append("extra")
    if later:
        paths.append("later")
    for path in paths:
        file = WORK / f"{path}{n}"
        while not file.exists():
            time.sleep(2)
        for r, b, t, rule, k in rows(file):
            if path != "quick":
                assert decisions[b][0] == r and decisions[b][1] == "open"
            decisions[b] = (r, t, rule, k, path)
    return decisions


def short_sources(wanted):
    """Match exact small reducts even outside earlier frontier ledgers."""
    keys = {b.encode() for b in wanted if len(b) <= 38}
    paths = [out(32) / "programs.csv.gz"]
    for size in (34, 35, 36, 37, 38):
        paths.extend(sorted(out(size).glob("strict*.csv.gz")))
    for path in paths:
        with gzip.open(path) as stream:
            fields = next(stream).decode().strip().split(",")
            for line in stream:
                if line.partition(b",")[0] in keys:
                    row = dict(zip(fields, line.decode().strip().split(",")))
                    yield row["program"], row["always"], row["input"]
    for b in wanted:
        if len(b) in (39, 40):
            _, t, _, k = ranges.lookup(b)
            if t != "open":
                yield b, t, k


def inherited(last):
    prior = previous()
    wanted = set()
    for n in range(41, last + 1):
        for b, (_, t, *_) in read(n, extra=True, later=True).items():
            if len(b) <= 40 and t == "open" and b not in prior:
                wanted.add(b)
    for b, t, k in short_sources(wanted):
        assert t in ("yes", "no") and k.isdigit(), (b, t, k)
        prior[b] = t, k, b
    return prior


def publish(n, old, prior):
    folder = out(n)
    decisions = read(n, extra=True, later=True)
    assert not old.keys() & decisions.keys()
    with (
        gzip.GzipFile(folder / "proofs.csv.gz", "wb", mtime=0, compresslevel=3) as raw,
        io.TextIOWrapper(raw) as stream,
    ):
        w = csv.writer(stream, lineterminator="\n")
        w.writerow(["rank", "reduct", "always", "proof", "input", "phase", "source"])
        for b, (r, t, rule, k, phase) in decisions.items():
            source = ""
            if b in prior:
                pt, pk, pb = prior[b]
                assert t in ("open", pt), (b, t, pt)
                if t == "open":
                    t, k, source = pt, pk, pb
                    rule, phase = "transfer", "prior"
            w.writerow((r, b, t, rule, k, phase, source))
            old[b] = (t, rule, int(k) if k else "") if t != "open" else NATIVE[0]
    del decisions
    counts = Counter()
    codes = {p: i for i, p in NATIVE.items()}
    deferred = 0
    with (folder / "strict.bin.gz").open("wb") as ledger, (folder / "frontier.csv").open("w") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["rank", "program", "reduct"])
        for _, a, end, _ in shards(n):
            data = bytearray((WORK / f"flow{n}" / str(a)).read_bytes())
            assert len(data) == end - a
            # Count native labels before filling all zero slots.
            for code in set(data):
                assert code in NATIVE
                if code:
                    counts[code] += data.count(code)
            todo = data.count(0)
            deferred += todo
            for line in (WORK / f"refined{n}" / f"{a}.terms").read_text().splitlines():
                rank, b = line.split()
                r = int(rank)
                if data[r - a]:
                    continue
                key = old[b]
                code = codes.setdefault(key, len(codes))
                data[r - a] = code
                counts[code] += 1
                todo -= 1
                if not code:
                    w.writerow((rank, ranges.program(n, r), b))
            assert not todo
            ledger.write(zlib.compress(data, level=4, wbits=31))
    stats = Counter()
    labels = [["byte", "always", "proof", "input", "programs"]]
    peak = 0
    for (t, r, k), code in codes.items():
        c = counts[code]
        if not c:
            continue
        labels.append([code, t, r, k, c])
        stats[t] += c
        if t == "no":
            peak = max(peak, k)
    assert stats.total() == ranges.size(n)
    write(folder, "labels.csv", labels)
    write(
        folder,
        "summary.csv",
        [
            ["bits", "programs", "yes", "no", "open", "python_pass", "max_failure_witness"],
            [n, ranges.size(n), stats["yes"], stats["no"], stats["open"], deferred, peak],
        ],
    )
    print(n, stats, peak, flush=True)


if __name__ == "__main__":
    assert __debug__
    prior = inherited(int(sys.argv[1]))
    old = {}
    for i in range(41, int(sys.argv[1]) + 1):
        publish(i, old, prior)
