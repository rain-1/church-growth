"""Search, replay or publish the 41-bit slice of the joint frontier."""

import csv
import sys
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

import blc
import dag38
import forcing41
import induct41
import numerals
import odd41
import round5
import stacks41
import tier35
from continue40 import write

LEDGER = Path("results/round6.csv")
HEADER = ["case", "reduct", "source", "programs", "always", "proof", "input", "parameters"]


def point(g, n):
    return dag38.classify(g, n, 32, 12, 12000, 2) == "+" or numerals.concrete(g, n, 5000) is True


def proves(g, t, r, k, p):
    if t == "yes":
        if not all(point(g, i) for i in range(k)):
            return False
        if r == "observations":
            return k >= 2 and len(p) in (2, 3) and induct41.decide(g, k, len(p) == 3) == p
        if r == "countdown":
            return k == 2 and stacks41.decide(g)
        if r == "hybrid":
            mod, mode = p
            return all(dag38.classify(g, n, k, mod, 4200, mode) == "+" for n in range(k, k + mod))
    if t == "no":
        if r == "odd-reversal":
            return k == 3 and odd41.rejects(g)
        if r in ("demand", "demand-probe"):
            mode, probe = p
            return (
                bool(probe) == (r == "demand-probe")
                and probe in (0, 1, 2)
                and forcing41.forces(g, k, 15000, mode, probe)
            )
        if r in ("hybrid", "demand-dag"):
            cap, mod, mode, budget = p
            return dag38.classify(g, k, cap, mod, budget, mode) == (
                "div" if r == "demand-dag" else "-"
            )
    return False


def solve(g):
    if stacks41.decide(g) and all(point(g, i) for i in range(2)):
        return "yes", "countdown", 2, ()
    for n in range(2, 6):
        if dag38.classify(g, n, 12, 12, 1800, 2) == "+":
            continue
        for mode, probe in [(1, 0), (0, 0), (2, 0), (0, 1), (2, 1), (0, 2), (2, 2)]:
            if forcing41.forces(g, n, 15000, mode, probe):
                return "no", "demand-probe" if probe else "demand", n, (mode, probe)
        for cap, mod, mode, budget in [
            (8, 12, 8, 6000),
            (32, 12, 8, 6000),
            (4, 2, 4, 4200),
            (6, 6, 4, 4200),
            (10, 12, 4, 4200),
            (28, 12, 2, 30000),
            (40, 12, 6, 12000),
            (257, 12, 6, 12000),
            (512, 12, 6, 30000),
            (65537, 12, 6, 12000),
        ]:
            v = dag38.classify(g, n, cap, mod, budget, mode)
            if v in ("-", "div"):
                return "no", "demand-dag" if v == "div" else "hybrid", n, (cap, mod, mode, budget)
            if v == "+":
                break
    if odd41.rejects(g):
        return "no", "odd-reversal", 3, ()
    for cap, mod in ((4, 2), (6, 6), (10, 12)):
        if proves(g, "yes", "hybrid", cap, (mod, 4)):
            return "yes", "hybrid", cap, (mod, 4)
    for k in (2, 4):
        if not all(point(g, i) for i in range(k)):
            break
        for split in (False, True):
            if p := induct41.decide(g, k, split):
                return "yes", "observations", k, p
    return "open", "unresolved", "", ()


def item(row):
    i, b, src, count = row
    t, r, k, p = solve(blc.parse(b))
    return i, b, src, count, t, r, k, " ".join(map(str, p))


def rows():
    with LEDGER.open() as stream:
        return list(csv.DictReader(stream))


def resolved(records):
    return {
        row["reduct"]: (row["source"], row["always"], row["proof"], int(row["input"]))
        for row in records
        if row["always"] != "open"
    }


def verify(records):
    assert __debug__
    keys = [row["reduct"] for row in records]
    assert len(keys) == len(set(keys)) and keys == sorted(keys)
    for i, row in enumerate(records):
        b = row["reduct"]
        assert int(row["case"]) == i and len(b) == 41
        g = blc.parse(b)
        assert tier35.simplify(blc.parse(row["source"])) == g
        if row["always"] != "open":
            assert proves(
                g,
                row["always"],
                row["proof"],
                int(row["input"]),
                tuple(map(int, row["parameters"].split())),
            ), row
    print(len(keys), Counter((r["always"], r["proof"]) for r in records), flush=True)


def search():
    if LEDGER.exists():
        cases = [(r["case"], r["reduct"], r["source"], r["programs"]) for r in rows()]
    else:
        with LEDGER.with_name("remaining44.csv").open() as stream:
            cases = [
                (i, r["reduct"], r["first_program"], r["programs"])
                for i, r in enumerate(row for row in csv.DictReader(stream) if row["bits"] == "41")
            ]
    with Pool(5, initializer=sys.setrecursionlimit, initargs=(10000,)) as pool:
        results = list(pool.imap(item, cases))
    records = [dict(zip(HEADER, map(str, row))) for row in results]
    verify(records)
    if LEDGER.exists():
        assert records == rows()
    else:
        write(LEDGER.parent, LEDGER.name, [HEADER, *results])


def publish(records):
    d = resolved(records)
    existing = {
        b: (count, src) for _, b, count, _, _, src in list(round5.remaining())[1:] if len(b) == 41
    }
    assert existing == {r["reduct"]: (int(r["programs"]), r["source"]) for r in records}
    for n in range(41, 45):
        round5.update(n, d, "round6")
    write(LEDGER.parent, "remaining44.csv", round5.remaining())


if __name__ == "__main__":
    assert __debug__
    sys.setrecursionlimit(10000)
    if sys.argv[1:] == ["search"]:
        search()
    else:
        data = rows()
        verify(data)
        if sys.argv[1:] == ["publish"]:
            publish(data)
