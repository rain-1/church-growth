"""Replay and publish the next frontier without repeating the native census."""

import csv
import gzip
import io
import sys
import zlib
from collections import Counter
from functools import cache
from multiprocessing import Pool
from pathlib import Path

import atlas
import blc
import continue40
import dag38
import forget44
import frontier44
import numerals
import ranges
import tail_flow
import tier35
from census40 import WORK, out, rows
from continue40 import write
from phases44 import BLOCK

LEDGER = Path("results/round5.csv")
PASSES = [
    "points",
    "clocks",
    "forget",
    "structural",
    "raw",
    "contexts",
    "peel",
    "folding",
    "later",
    "deeper",
    "early",
    "suffix",
    "obstruction",
]


@cache
def read():
    with LEDGER.open() as f:
        return {
            r["reduct"]: (r["source"], r["always"], r["proof"], int(r["input"]))
            for r in csv.DictReader(f)
        }


def verify(item):
    b, (src, t, r, k) = item
    f = blc.parse(src)
    g = blc.parse(b)
    assert tier35.simplify(f) == g
    if r.startswith("obstruction-"):
        assert t == "no" and dag38.classify(g, k, int(r.split("-")[1]), 2, 1400, 3) == "-", item
        return
    if r == "suffix":
        assert frontier44.suffix(g) == (t, r, k), item
        return
    if r.startswith(("fold-", "early-")):
        _, cap, mod = r.split("-")
        cap, mod = int(cap), int(mod)

        def value(i):
            return dag38.classify(g, i, cap, mod, 3500, 2 if r.startswith("early-") else 1)

        if t == "yes":
            assert k == cap
            assert all(
                value(i) == "+" or (i < cap and numerals.concrete(g, i, 1500) is True)
                for i in range(cap + mod)
            ), item
        else:
            assert t == "no" and value(k) == "-", item
        return
    if t == "yes":
        assert frontier44.structural(g) == (t, r, k), item
        return
    assert t == "no"
    if r == "spine450":
        assert numerals.concrete(g, k, 450) is False
    elif r.startswith("point-"):
        _, cap, mod = r.split("-")
        assert dag38.classify(g, k, int(cap), int(mod), 350) == "-"
    elif r.startswith("clock-"):
        assert dag38.classify(g, k, int(r.split("-")[1]), 12, 400000) == "-"
    elif r.startswith(("raw-context-", "raw-slice-")):
        fields = r.split("-")
        term = (
            (f, atlas.numeral(k))
            if fields[1] == "context"
            else frontier44.slice_term(f, k, int(fields[2]))
        )
        assert term and tail_flow.analyze(term, int(fields[-1]), 14000, int(fields[-2])), item
    else:
        original = r.startswith("raw-")
        kind = r.removeprefix("raw-")
        assert kind in ("forget", "rigid") and forget44.prove(f if original else g, k) == kind, item


def audit(data):
    assert __debug__
    with Pool(5, initializer=sys.setrecursionlimit, initargs=(10000,)) as pool:
        pool.map(verify, data.items(), chunksize=12)
    print("verified", len(data), Counter(x[1] for x in data.values()), flush=True)


def collect():
    sources = frontier44.cases()
    d = {}
    for name in PASSES:
        for b, v in frontier44.read(WORK / f"round5-{name}").items():
            assert b not in d
            d[b] = (sources[b], *v)
    audit(d)
    if LEDGER.exists():
        raise FileExistsError(LEDGER)
    write(
        LEDGER.parent,
        LEDGER.name,
        [
            ["reduct", "source", "always", "proof", "input"],
            *((b, *d[b]) for b in sorted(d, key=lambda x: (len(x), x))),
        ],
    )


def earlier(bits):
    cached = read()
    b = blc.encode(tier35.simplify(blc.parse(bits)))
    if b in cached:
        _, t, r, k = cached[b]
        return t, r, str(k)


def remaining():
    """Distinct unresolved keys from the four large scans, shortest first."""
    hits = Counter()
    reps = {}
    for n in range(41, 45):
        with (out(n) / "frontier.csv").open() as stream:
            for row in csv.DictReader(stream):
                key = row["reduct"]
                hits[key] += 1
                reps.setdefault(key, (n, int(row["rank"]), row["program"]))
    yield ["bits", "reduct", "programs", "first_bits", "first_rank", "first_program"]
    for b in sorted(hits, key=lambda b: (len(b), b)):
        yield [len(b), b, hits[b], *reps[b]]


def update_proofs(folder, d, phase="round5"):
    path = folder / "proofs.csv.gz"
    tmp = path.with_suffix(".tmp")
    with (
        gzip.open(path, "rt") as src,
        gzip.GzipFile(tmp, "wb", mtime=0, compresslevel=3) as raw,
        io.TextIOWrapper(raw) as stream,
    ):
        writer = csv.writer(stream, lineterminator="\n")
        for row in csv.reader(src):
            b = row[1]
            if b in d:
                ref, t, r, k = d[b]
                if row[2] != "open":
                    # A 39 or 40 bit holdout may expand to an already decided reduct.
                    assert row[2] == t
                    writer.writerow(row)
                    continue
                row[2:] = t, r, k, phase, ref
            writer.writerow(row)
    tmp.replace(path)


def update(n, d, phase="round5"):
    folder = out(n)
    header, *frontier = rows(folder / "frontier.csv")
    labels, *table = rows(folder / "labels.csv")
    codes = {(t, r, k): int(i) for i, t, r, k, _ in table}
    assert codes["open", "unresolved", ""] == 0
    counts = Counter({int(i): int(c) for i, _, _, _, c in table})
    # Reserve two final labels for proofs indexed by rank. Keep the
    # verdict available from the byte alone, including for bulk readers.
    extra = folder / "by_rank.csv"
    details = list(rows(extra)) if extra.exists() else [["rank", "always", "proof", "input"]]
    changes = {}
    left = [header]
    for row in frontier:
        rank, b, key = row
        if key not in d:
            left.append(row)
            continue
        assert ranges.rank(b) == int(rank) and blc.encode(tier35.simplify(blc.parse(b))) == key
        _, t, r, k = d[key]
        label = (
            "raw-context"
            if r.startswith("raw-context-")
            else "raw-slice"
            if r.startswith("raw-slice-")
            else r
        )
        key = (t, label, str(k))
        if key not in codes and max(codes.values()) >= 253:
            key = (t, "by-rank", "")
            details.append([rank, t, r, str(k)])
        code = codes.setdefault(key, max(codes.values()) + 1)
        changes[int(rank)] = code
        counts[0] -= 1
        counts[code] += 1
    if not changes:
        return
    assert max(codes.values()) < 256 and counts[0] == len(left) - 1
    path = folder / "strict.bin.gz"
    tmp = path.with_suffix(".tmp")
    at = 0
    it = iter(sorted(changes))
    i = next(it, None)
    with gzip.open(path, "rb") as src, tmp.open("wb") as dest:
        while chunk := src.read(BLOCK):
            data = bytearray(chunk)
            while i is not None and i < at + len(data):
                assert i >= at and data[i - at] == 0
                data[i - at] = changes[i]
                i = next(it, None)
            dest.write(zlib.compress(data, level=4, wbits=31))
            at += len(data)
    assert at == ranges.size(n) and i is None
    stats = Counter()
    updated = [labels]
    for (t, r, k), code in codes.items():
        stats[t] += counts[code]
        updated.append((code, t, r, k, counts[code]))
    assert stats.total() == at
    fields, summary = rows(folder / "summary.csv")
    summary[2:5] = [stats[t] for t in ("yes", "no", "open")]
    summary[-1] = max(
        [int(k) for t, r, k in codes if t == "no" and k]
        + [int(k) for _, t, _, k in details[1:] if t == "no"]
    )
    if len(details) > 1:
        details[1:] = sorted(details[1:], key=lambda row: int(row[0]))
        assert len({int(row[0]) for row in details[1:]}) == len(details) - 1
        for t in ("yes", "no"):
            assert sum(row[1] == t for row in details[1:]) == counts[codes.get((t, "by-rank", ""))]
        write(folder, extra.name, details)
    update_proofs(folder, d, phase)
    tmp.replace(path)
    write(folder, "labels.csv", updated)
    write(folder, "frontier.csv", left)
    write(folder, "summary.csv", [fields, summary])
    print(n, len(changes), stats, flush=True)


if __name__ == "__main__":
    assert __debug__
    sys.setrecursionlimit(10000)
    if sys.argv[1:] == ["collect"]:
        collect()
    elif sys.argv[1:] == ["publish"]:
        cached = read()
        for n in (39, 40):
            continue40.update(n, earlier, "round5.csv")
        for n in range(41, 45):
            update(n, cached)
        write(LEDGER.parent, "remaining44.csv", remaining())
    else:
        audit(read())
