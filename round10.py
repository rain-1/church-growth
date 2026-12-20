"""Run the new rules on the whole frontier and verify incremental sweep results."""

import csv
import sys
from collections import Counter
from pathlib import Path

import blc
import dag38
import demand_table
import induct41
import reversal41
import round5
import round6
import round9
import tier35
from continue40 import write

LEDGER = Path("results/round10.csv")


def new_rules(g):
    if reversal41.decide(g) and all(
        dag38.classify(g, n, 20, 12, 12000, 6) == "+" for n in range(16)
    ):
        return "yes", "orbit", 16, ()
    for n in (2, 3, 4):
        p = demand_table.decide(g, n)
        if p is not None:
            return "no", "table-probe" if p[0] else "table", n, p


def proves(g, t, r, k, p):
    if r in ("orbit", "table", "table-probe"):
        return new_rules(g) == (t, r, k, p)
    return round9.proves(g, t, r, k, p)


def rows(ledger=LEDGER):
    with ledger.open() as stream:
        return list(csv.DictReader(stream))


def verify(records, check=proves):
    assert __debug__
    keys = [row["reduct"] for row in records]
    assert keys == sorted(set(keys), key=lambda b: (len(b), b))
    for i, row in enumerate(records):
        g = blc.parse(row["reduct"])
        assert i == int(row["case"]) and tier35.simplify(blc.parse(row["source"])) == g
        assert row["always"] in ("yes", "no")
        assert check(
            g,
            row["always"],
            row["proof"],
            int(row["input"]),
            tuple(map(int, row["parameters"].split())),
        ), row
    print(len(keys), Counter((r["always"], r["proof"]) for r in records), flush=True)


def collect(parts, ledger=LEDGER, search=new_rules, check=proves):
    """Treat chunk files as untrusted hints. Only publish replayed proofs."""
    if ledger.exists():
        raise FileExistsError(ledger)
    frontier = {b: (count, src) for _, b, count, _, _, src in list(round5.remaining())[1:]}
    d = {}
    for b in frontier:
        v = search(blc.parse(b))
        if v:
            d[b] = v
    print("New rules", len(d), flush=True)
    for path in parts:
        with open(path) as stream:
            for row in csv.reader(stream):
                if len(row) != 8:
                    continue
                _, b, _, _, t, r, k, params = row
                if b not in frontier or t not in ("yes", "no"):
                    continue
                if b in d:
                    assert d[b][0] == t, b
                    continue
                g = blc.parse(b)
                k = int(k)
                p = tuple(map(int, params.split()))
                if r == "observations":
                    # Search starts can differ between Python builds.
                    p = induct41.decide(g, k, len(p) == 3)
                    if not p:
                        continue
                if proves(g, t, r, k, p):
                    d[b] = (t, r, k, p)
    result = []
    for b, (count, src) in frontier.items():
        if b in d:
            t, r, k, p = d[b]
            result.append([len(result), b, src, count, t, r, k, " ".join(map(str, p))])
    verify([dict(zip(round6.HEADER, row, strict=True)) for row in result], check)
    write(ledger.parent, ledger.name, [round6.HEADER, *result])


def publish(records, phase="round10"):
    d = round6.resolved(records)
    current = {b: (count, src) for _, b, count, _, _, src in list(round5.remaining())[1:]}
    assert all(current[r["reduct"]] == (int(r["programs"]), r["source"]) for r in records)
    for n in range(41, 45):
        round5.update(n, d, phase)
    write(LEDGER.parent, "remaining44.csv", round5.remaining())


if __name__ == "__main__":
    assert __debug__
    sys.setrecursionlimit(10000)
    if sys.argv[1:2] == ["collect"]:
        collect(sys.argv[2:])
    else:
        data = rows()
        verify(data)
        if sys.argv[1:] == ["publish"]:
            publish(data)
