"""Replay the remaining 37-bit contenders and the 38-41 transfer test."""
import argparse
from collections import Counter
import csv
from pathlib import Path

import blc
import census606
import diagonal619
import demand608
import fixed616
import frontier614
import nested617
import probes618
from screen37 import beta
from symbolic import lam, small
import towers615

DEST = Path(__file__).parent / "results/round620"
NEW = (("615-towers", towers615), ("616-fixed", fixed616),
       ("617-nested", nested617), ("618-probes", probes618),
       ("619-diagonal", diagonal619))


def variants(t):
    """Use only the original program and forward reductions after supplying input."""
    seen = set()
    for path, start in (("source", t), ("input", ((t, 0),))):
        if path == "input" and lam(t):
            continue
        v = start
        for steps in range(13):
            if v in seen or not small(v, 80):
                break
            seen.add(v)
            yield path, steps, v
            v = beta(v)


def decide(t):
    for path, steps, v in variants(t):
        for name, module in NEW:
            if grade := module.prove(v):
                yield name, grade, path, steps, v
        for note, method, grade in census606.classify(v):
            yield f"{note}-{method}", grade, path, steps, v
        # The delayed-reset proof depends on exact syntax, even on a reduct.
        rank = str(demand608.CASES.get(v, ""))
        for name, grade in frontier614.claims(v, rank):
            yield name, grade, path, steps, v


def proof(row):
    t = census606.source(row)
    proofs = list(decide(t))
    if not proofs:
        return
    name, grade, path, steps, v = proofs[0]
    assert all(p[1] in frontier614.GRADES for p in proofs)
    return dict(note=name, bound=grade, path=path, steps=steps, matched=blc.encode(v),
                methods=" ".join(dict.fromkeys(p[0] for p in proofs)))


def previous(name):
    with (frontier614.DEST / (name+".csv")).open() as f:
        return census606.index(list(csv.DictReader(f)))


def census():
    clock, total = previous("open37"), previous("total37")
    union = clock | total
    assert (len(clock), len(total), len(union)) == (44, 81, 87)
    assert all(total[b] == clock[b] for b in clock.keys() & total.keys())
    ledger, resolved = [], set()
    for b, row in sorted(union.items(), key=lambda item: int(item[1]["rank"])):
        p = proof(row)
        if p:
            resolved.add(b)
        else:
            p = dict(note="", bound="open", path="", steps="", matched="", methods="")
        ledger.append(dict({k: row[k] for k in census606.FIELDS},
                           before=row["bound"], clock=int(b in clock),
                           total=int(b in total), **p))
    print("37 bits", Counter(r["note"] for r in ledger), Counter(r["bound"] for r in ledger))
    yield "ledger", ledger
    for name, queue in (("open37", clock), ("total37", total)):
        rows = [r for b, r in queue.items() if b not in resolved]
        print(name, len(queue), "->", len(rows), Counter(r["bound"] for r in rows))
        yield name, rows
    hits, remaining = [], []
    for row in previous("remaining").values():
        if p := proof(row):
            hits.append(dict(row, **p))
        else:
            remaining.append(row)
    assert len(hits) + len(remaining) == 3694
    for size in "38 39 40 41".split():
        rows = [r for r in hits if r["bits"] == size]
        print(size, len(rows), "matches", Counter(r["note"] for r in rows))
    print("Transfer", len(hits), "new ceilings,", len(remaining), "remaining")
    yield "transfer", hits
    yield "remaining", remaining


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    write = parser.parse_args().write
    for name, rows in census():
        frontier614.save(name, rows, write, dest=DEST)
    print("Tables", "written" if write else "match byte for byte")
