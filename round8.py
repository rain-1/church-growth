"""Search, replay or publish the eighth pass over all remaining frontier rows."""

import csv
import signal
import sys
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

import blc
import dag38
import dag41
import forcing41
import induct41
import numerals
import round5
import round6
import tier35
from continue40 import write

LEDGER = Path("results/round8.csv")
HEADER = ["case", "reduct", "source", "programs", "always", "proof", "input", "parameters"]


def point(g, n):
    return dag38.classify(g, n, 32, 12, 12000, 2) == "+" or numerals.concrete(g, n, 5000) is True


def extra(g):
    """Rules beyond round6: exact mid-range rejections, wider moduli, deeper forcing."""
    for n in range(2, 10):
        try:
            v = dag41.classify(g, n, 1000, 12, 120000, 2)
        except Exception:
            v = "?"
        if v == "div":
            return "no", "wide-div", n, ()
        if v == "-":
            return "no", "wide-dag", n, ()
    for cap, mod in ((4, 24), (8, 24), (4, 60), (8, 60)):
        if not all(point(g, i) for i in range(cap)):
            break
        try:
            vs = [dag41.classify(g, n, cap, mod, 40000, 2) for n in range(cap, cap + mod)]
        except Exception:
            continue
        if all(v == "+" for v in vs):
            return "yes", "wide-mod", cap, (mod,)
    for n in range(2, 6):
        for mode in (0, 1, 2):
            for probe in (0, 1, 2):
                try:
                    if forcing41.forces(g, n, 150000, mode, probe):
                        return "no", "deep-demand-probe" if probe else "deep-demand", n, (mode, probe)
                except Exception:
                    pass
    for k in (3, 6):
        for split in (False, True):
            try:
                p = induct41.decide(g, k, split)
            except Exception:
                p = None
            if p and all(point(g, i) for i in range(k)):
                return "yes", "observations", k, p
    return "open", "unresolved", "", ()


def solve(g):
    t, r, k, p = round6.solve(g)
    if t != "open":
        return t, r, k, p
    return extra(g)


def proves(g, t, r, k, p):
    if round6.proves(g, t, r, k, p):
        return True
    if r == "wide-div":
        return t == "no" and dag41.classify(g, k, 1000, 12, 120000, 2) == "div"
    if r == "wide-dag":
        return t == "no" and dag41.classify(g, k, 1000, 12, 120000, 2) == "-"
    if r == "wide-mod":
        mod, = p
        return (
            t == "yes"
            and all(point(g, i) for i in range(k))
            and all(dag41.classify(g, n, k, mod, 40000, 2) == "+" for n in range(k, k + mod))
        )
    if r in ("deep-demand", "deep-demand-probe"):
        mode, probe = p
        return (
            t == "no"
            and bool(probe) == (r == "deep-demand-probe")
            and forcing41.forces(g, k, 150000, mode, probe)
        )
    return False


class Timeout(Exception):
    pass


def item(row):
    signal.alarm(150)
    try:
        i, b, src, count = row
        t, r, k, p = solve(blc.parse(b))
        return i, b, src, count, t, r, k, " ".join(map(str, p))
    except Timeout:
        i, b, src, count = row
        return i, b, src, count, "open", "unresolved", "", ()
    finally:
        signal.alarm(0)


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
    assert len(keys) == len(set(keys)) and keys == sorted(keys, key=lambda b: (len(b), b))
    for i, row in enumerate(records):
        b = row["reduct"]
        assert int(row["case"]) == i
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
                for i, r in enumerate(csv.DictReader(stream))
            ]
    signal.signal(signal.SIGALRM, lambda *a: (_ for _ in ()).throw(Timeout()))
    with Pool(5, initializer=sys.setrecursionlimit, initargs=(10000,)) as pool:
        results = list(pool.imap(item, cases, chunksize=4))
    records = [dict(zip(HEADER, map(str, row))) for row in results]
    verify(records)
    if LEDGER.exists():
        assert records == rows()
    else:
        write(LEDGER.parent, LEDGER.name, [HEADER, *results])


def publish(records):
    d = resolved(records)
    existing = {
        b: (count, src) for _, b, count, _, _, src in list(round5.remaining())[1:]
    }
    ledger = {r["reduct"]: (int(r["programs"]), r["source"]) for r in records}
    assert all(existing.get(b) == v for b, v in ledger.items())
    for n in range(41, 45):
        round5.update(n, d, "round8")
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
