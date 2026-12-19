"""Refine and replay the strict ledger for the 39- and 40-bit census."""

import csv
import gzip
import sys
from collections import Counter
from multiprocessing import Pool

import balance40
import blc
import dag38
import powers40
import ranges
import tier35
from census40 import out, rows
from resolve40 import probe


def tail(g, proof, k):
    if proof == "powers":
        return powers40.evaluate(g, k)
    if proof == "nested-powers":
        return powers40.evaluate(g, k, deep=True)
    if proof == "residue-powers":
        return all(powers40.evaluate(g, k, i, deep=True) for i in range(12))
    return k == 2 and balance40.decide(g) == proof


def check(g, t, proof, k):
    if t == "no":
        return proof == "dag64" and dag38.classify(g, k, 64) == "-"
    return t == "yes" and tail(g, proof, k) and all(probe(g, i) == "+" for i in range(k))


def refine(b):
    g = tier35.simplify(blc.parse(b))
    rule = balance40.decide(g)
    choices = [(rule, 2)] if rule else []
    choices.extend([("powers", 2), ("nested-powers", 2), ("residue-powers", 8)])
    for name, k in choices:
        if check(g, "yes", name, k):
            return "yes", name, str(k)
    for k in range(2, 9):
        if dag38.classify(g, k, 64) == "-":
            return "no", "dag64", str(k)


def write(root, name, records):
    with (root / name).open("w") as f:
        csv.writer(f, lineterminator="\n").writerows(records)


def update(n, search=refine, ledger_name="round2.csv"):
    assert __debug__
    root = out(n)
    front, *old = rows(root / "frontier.csv")
    with Pool(5) as pool:
        proofs = pool.map(search, [r[1] for r in old], chunksize=2)
    extra = {r[1]: p for r, p in zip(old, proofs, strict=True) if p}
    if not extra:
        return
    labels, *table = rows(root / "labels.csv")
    by_code = {int(i): (t, r, k) for i, t, r, k, c in table}
    codes = {p: i for i, p in by_code.items()}
    with gzip.open(root / "strict.bin.gz", "rb") as f:
        data = bytearray(f.read())
    assert len(data) == ranges.size(n)
    ledger, *records = rows(root / "resolutions.csv")
    changes = []
    for row in records:
        rank, _j, b, t, r, k, _x = row
        if b not in extra:
            continue
        p = extra[b]
        assert t == "open" and by_code[data[int(rank)]] == (t, r, k)
        assert ranges.rank(b) == int(rank)
        code = codes.setdefault(p, max(codes.values()) + 1)
        data[int(rank)] = code
        row[3:] = [*p, ""]
        changes.append(row)
    assert len(changes) == len(extra)
    stats = Counter()
    updated = []
    for p, i in sorted(codes.items(), key=lambda z: z[1]):
        count = data.count(i)
        if count:
            updated.append([i, *p, count])
        stats[p[0]] += count
    assert stats.total() == len(data) and stats["open"] == len(old) - len(changes)
    hi = max(int(k) for _, t, r, k, c in updated if t == "no")
    summary = next(rows(root / "summary.csv"))
    write(
        root,
        "summary.csv",
        [summary, [n, len(data), stats["yes"], stats["no"], stats["open"], len(records), hi]],
    )
    write(root, "labels.csv", [labels, *updated])
    write(root, "resolutions.csv", [ledger, *records])
    write(root, "frontier.csv", [front, *(r for r in old if r[1] not in extra)])
    write(root, ledger_name, [ledger, *changes])
    with gzip.GzipFile(root / "strict.bin.gz", "wb", mtime=0, compresslevel=6) as f:
        f.write(data)
    print(n, stats, Counter(r[4] for r in changes), flush=True)


def negative_control(row):
    """Check all new positive rules whose tail contains this rejected input."""
    b, k = row
    g = tier35.simplify(blc.parse(b))
    if (
        balance40.decide(g)
        or powers40.evaluate(g)
        or powers40.evaluate(g, deep=True)
        or (k >= 8 and powers40.evaluate(g, 8, k % 12, deep=True))
    ):
        raise AssertionError((b, k))


def controls():
    todo = [
        (b, int(k))
        for n in (39, 40)
        for _, _, b, t, r, k, _ in list(rows(out(n) / "resolutions.csv"))[1:]
        if t == "no" and int(k) >= 2
    ]
    with Pool(5) as pool:
        pool.map(negative_control, todo, chunksize=4)
    print(len(todo), "negative controls passed")


if __name__ == "__main__":
    if sys.argv[1:] == ["controls"]:
        controls()
        sys.exit(0)
    for n in map(int, sys.argv[1:]):
        update(n)
