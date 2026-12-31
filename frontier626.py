"""Replay both 37-bit queues with separate conclusions for partiality and size."""
import argparse
from collections import Counter
import csv
from pathlib import Path

import blc
from census606 import FIELDS, index, source
from frontier614 import save
import frontier620
import strip621
import updates622
import fixed623
import more624
import classes625

DEST = Path(__file__).parent / "results/round626"
METHODS = (("622-updates", updates622), ("623-fixed", fixed623),
           ("624-more", more624), ("625-classes", classes625))


def previous(name):
    with (frontier620.DEST / (name+".csv")).open() as f:
        return index(list(csv.DictReader(f)))


def claims(t):
    for path, steps, v in frontier620.variants(t):
        if strip621.matches(v):
            yield "621-strip", "partial", path, steps, v
        for name, module in METHODS:
            if grade := module.prove(v):
                assert grade == "below-L"
                if module is classes625:
                    name = "625-" + module.classify(v)
                yield name, grade, path, steps, v


def proof(row):
    proofs = list(claims(source(row)))
    if not proofs:
        return dict(note="", bound="open", path="", steps="", matched="", methods="")
    name, grade, path, steps, v = min(proofs, key=lambda p: p[1] == "partial")
    return dict(note=name, bound=grade, path=path, steps=steps, matched=blc.encode(v),
                methods=" ".join(dict.fromkeys(p[0] for p in proofs)))


def census():
    clock, total = previous("open37"), previous("total37")
    union = clock | total
    assert (len(clock), len(total), len(union)) == (25, 61, 64)
    assert all(clock[b] == total[b] for b in clock.keys() & total.keys())
    ledger, low, partial = [], set(), set()
    for b, row in sorted(union.items(), key=lambda pair: int(pair[1]["rank"])):
        p = proof(row)
        if p["bound"] == "below-L":
            low.add(b)
        if p["bound"] == "partial":
            partial.add(b)
        ledger.append(dict({k: row[k] for k in FIELDS}, before=row["bound"],
                           clock=int(b in clock), total=int(b in total), **p))
    print("37 bits", Counter(r["bound"] for r in ledger))
    yield "ledger", ledger
    for name, flag, queue, removed in (("open37", "clock", clock, low),
                                        ("total37", "total", total, low | partial)):
        rows = [r for b, r in queue.items() if b not in removed]
        print(name, len(queue), "->", len(rows), Counter(r["bound"] for r in rows))
        print("removed", Counter(r["note"] for r in ledger if r[flag] and r["program"] in removed))
        yield name, rows

    larger = previous("remaining")
    assert len(larger) == 3615
    hits, remaining = [], []
    for row in larger.values():
        p = proof(row)
        if p["bound"] != "open":
            hits.append(dict(row, **p))
        if p["bound"] != "below-L":
            remaining.append(row)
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
    strip621.check()
    for name, rows in census():
        save(name, rows, write, dest=DEST)
    print("Tables", "written" if write else "match byte for byte")
