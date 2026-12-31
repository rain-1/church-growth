"""Replay both queues after the discovery of Cascade (report 631)."""
import argparse
from collections import Counter
import csv
from pathlib import Path

import aligned630
import blc
from census606 import FIELDS, index, source
import degree630
import depth628
import fixed629
from frontier614 import save
from frontier620 import variants
import frontier626
import more630
import periods627
import updates628

DEST = Path(__file__).parent / "results/round631"
METHODS = (("628-updates", updates628), ("629-fixed", fixed629),
           ("630-more", more630), ("630b-aligned", aligned630),
           ("630c-degree", degree630))
LEADER = blc.encode(updates628.SOURCE)


def previous(name):
    with (frontier626.DEST / (name+".csv")).open() as f:
        return index(list(csv.DictReader(f)))


def claims(t):
    for path, steps, v in variants(t):
        for name, module in METHODS:
            if grade := module.prove(v):
                assert grade in ("above-Clock-partial", "below-L")
                yield name, grade, path, steps, v


def proof(row):
    proofs = list(claims(source(row)))
    if not proofs:
        return dict(note="", bound="open", path="", steps="", matched="", methods="")
    name, grade, path, steps, v = proofs[0]
    assert all(p[1] == grade for p in proofs)
    return dict(note=name, bound=grade, path=path, steps=steps, matched=blc.encode(v),
                methods=" ".join(dict.fromkeys(p[0] for p in proofs)))


def census():
    clock, total = previous("open37"), previous("total37")
    union = clock | total
    assert (len(clock), len(total), len(union)) == (14, 28, 30)
    assert all(clock[b] == total[b] for b in clock.keys() & total.keys())
    ledger, low, high = [], set(), set()
    for b, row in sorted(union.items(), key=lambda pair: int(pair[1]["rank"])):
        p = proof(row)
        if p["bound"] == "below-L":
            low.add(b)
        if p["bound"] == "above-Clock-partial":
            high.add(b)
        ledger.append(dict({k: row[k] for k in FIELDS}, before=row["bound"],
                           clock=int(b in clock), total=int(b in total), **p))
    # A different above-Clock result could still be a rival to Cascade.
    assert high == {LEADER} and LEADER in clock
    print("37 bits", Counter(r["bound"] for r in ledger))
    print("Leader among comparisons", updates628.RANK, LEADER)
    yield "ledger", ledger
    # Low loses to P and hence Cascade. The leader is partial.
    for name, flag, queue in (("open37", "clock", clock), ("total37", "total", total)):
        rows = [r for b, r in queue.items() if b not in low | high]
        print(name, len(queue), "->", len(rows), Counter(r["bound"] for r in rows))
        print("decisions", Counter(r["note"] for r in ledger if r[flag] and r["note"]))
        yield name, rows

    # All these methods give computable ceilings, including the ones with
    # a lower bound above Clock. This transfer screen only asks for ceilings.
    larger = previous("remaining")
    assert len(larger) == 3597
    hits, remaining = [], []
    for row in larger.values():
        p = proof(row)
        if p["bound"] == "open":
            remaining.append(row)
        else:
            hits.append(dict(row, **p))
    for size in "38 39 40 41".split():
        rows = [r for r in hits if r["bits"] == size]
        print(size, Counter(r["note"] for r in rows), Counter(r["bound"] for r in rows))
    print("Transfer", len(hits), "new ceilings,", len(remaining), "remaining")
    yield "transfer", hits
    yield "remaining", remaining


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    write = parser.parse_args().write
    periods627.check()
    depth628.check()
    for name, module in METHODS:
        module.check()
    for name, rows in census():
        save(name, rows, write, dest=DEST)
    print("Tables", "written" if write else "match byte for byte")
