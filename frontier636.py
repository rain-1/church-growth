"""Replay both queues for the seven Cascade challengers (report 636)."""
import argparse
from collections import Counter
import csv
from pathlib import Path

import blc
from census606 import FIELDS, index, source
import fixed633
from frontier614 import save
from frontier620 import variants
import frontier631
import gap635
import mixed632
import more634
import square635

DEST = Path(__file__).parent / "results/round636"
METHODS = (("633-fixed", fixed633), ("634-more", more634))


def previous(name, prior=frontier631.DEST):
    with (prior / (name+".csv")).open() as f:
        return index(list(csv.DictReader(f)))


def claims(t, methods=METHODS):
    for path, steps, v in variants(t):
        for name, module in methods:
            if grade := module.prove(v):
                assert grade in ("partial", "below-L")
                yield name, grade, path, steps, v


def proof(row, methods=METHODS):
    proofs = list(claims(source(row), methods))
    if not proofs:
        return dict(note="", bound="open", path="", steps="", matched="", methods="")
    name, grade, path, steps, v = proofs[0]
    assert all(p[1] == grade for p in proofs)
    return dict(note=name, bound=grade, path=path, steps=steps, matched=blc.encode(v),
                methods=" ".join(dict.fromkeys(p[0] for p in proofs)))


def census(*, prior=frontier631.DEST, pool=None, methods=METHODS, sizes=(7, 22, 23, 3586)):
    cascade, total = previous("open37", prior), previous("total37", prior)
    union = cascade | total
    assert (len(cascade), len(total), len(union)) == sizes[:3]
    assert all(cascade[b] == total[b] for b in cascade.keys() & total.keys())
    ledger, low, partial = [], set(), set()
    for b, row in sorted(union.items(), key=lambda pair: int(pair[1]["rank"])):
        p = proof(row, methods)
        if p["bound"] == "below-L":
            low.add(b)
        if p["bound"] == "partial":
            partial.add(b)
        ledger.append(dict({k: row[k] for k in FIELDS}, before=row["bound"],
                           cascade=int(b in cascade), total=int(b in total), **p))
    print("37 bits", Counter(r["bound"] for r in ledger))
    yield "ledger", ledger
    for name, flag, queue, removed in (("open37", "cascade", cascade, low),
                                        ("total37", "total", total, low | partial)):
        rows = [r for b, r in queue.items() if b not in removed]
        print(name, len(queue), "->", len(rows), Counter(r["bound"] for r in rows))
        print("decisions", Counter(r["note"] for r in ledger if r[flag] and r["program"] in removed))
        yield name, rows

    # A partiality result by itself cannot establish a computable ceiling.
    larger = previous("remaining", pool or prior)
    assert len(larger) == sizes[3]
    hits, remaining = [], []
    for row in larger.values():
        p = proof(row, methods)
        if p["bound"] != "below-L":
            remaining.append(row)
        if p["bound"] != "open":
            hits.append(dict(row, **p))
    for size in "38 39 40 41".split():
        rows = [r for r in hits if r["bits"] == size]
        print(size, Counter(r["note"] for r in rows), Counter(r["bound"] for r in rows))
    print("Transfer", len(larger)-len(remaining), "new ceilings,", len(remaining), "remaining")
    yield "transfer", hits
    yield "remaining", remaining


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    write = parser.parse_args().write
    mixed632.check()
    gap635.check()
    square635.check()
    for name, module in METHODS:
        module.check()
    for name, rows in census():
        save(name, rows, write, dest=DEST)
    print("Tables", "written" if write else "match byte for byte")
