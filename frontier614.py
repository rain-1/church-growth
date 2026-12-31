"""Replay both 37-bit queues from the frozen 606 archive. See report 614."""
import argparse
from collections import Counter
import csv
import io
from pathlib import Path

import arguments609
import budget613
from census606 import BASE, FIELDS, index, next_size, publish, source
import copies610
import counter613
import demand608
import fixed607
import guard612
import power613
import word613

DEST = Path(__file__).parent / "results/round614"
GRADES = ("below-L", "below-B", "below-P")
PROVERS = (("607-fixed", fixed607), ("608-demand", demand608),
           ("609-arguments", arguments609), ("610-copies", copies610),
           ("611-wrappers", copies610), ("612-guards", guard612),
           ("613-powers", power613), ("613-words", word613),
           ("613-budgets", budget613), ("613-counter", counter613))


def claims(t, rank):
    for name, module in PROVERS:
        if module is copies610:
            info = module.recognize(t)
            if info is None or not name.startswith(str(info[0])):
                continue
        if grade := module.prove(t):
            if grade == "below-D":
                # A separate comparison with P in 608. Below D alone would
                # only settle Clock, so never propagate it to new matches.
                assert module is demand608 and rank == "15746927"
                grade = "below-P"
            assert grade in GRADES
            yield name, grade


def census():
    unrestricted, transfers, candidates = next_size()
    for file, rows in (("open37", unrestricted), ("transfers37", transfers),
                       ("total37", candidates)):
        publish(file, rows, False)
    active, total = index(unrestricted), index(candidates)
    assert all(active[b] == total[b] for b in active.keys() & total.keys())
    union = active | total
    assert len(union) == 173
    ledger, resolved = [], set()
    for b, r in sorted(union.items(), key=lambda item: int(item[1]["rank"])):
        proofs = list(claims(source(r), r["rank"]))
        grade, note = "open", ""
        if proofs:
            note, grade = min(proofs, key=lambda x: GRADES.index(x[1]))
            resolved.add(b)
        ledger.append(dict({k: r[k] for k in FIELDS}, before=r["bound"],
                           clock=int(b in active), total=int(b in total),
                           after=grade, note=note,
                           proofs=" ".join(f"{n}/{g}" for n, g in proofs)))
    summary = []
    for name, _ in PROVERS:
        chosen = [r for r in ledger if r["note"] == name]
        stats = dict(note=name, matches=sum(name+"/" in r["proofs"] for r in ledger),
                     first=len(chosen), unknown=sum(r["before"] == "?" for r in chosen),
                     computable=sum(r["before"] == "computable" for r in chosen),
                     wide=sum(r["before"] == "wide" for r in chosen),
                     total=sum(r["total"] for r in chosen))
        summary.append(stats)
        print(*stats.values())
    print("New grades", dict(Counter(r["after"] for r in ledger)))
    yield "ledger", ledger
    yield "summary", summary
    for name, queue in (("open37", active), ("total37", total)):
        rows = [r for b, r in queue.items() if b not in resolved]
        print(name, len(queue), "->", len(rows), dict(Counter(r["bound"] for r in rows)))
        yield name, rows


def transfer():
    """Keep earlier clock matches separate from fresh hits on the 529 survivors."""
    hits, remaining = [], []
    for n in range(38, 42):
        with (BASE / "round521" / f"matrix{n}.csv").open() as f:
            matrix = index(list(csv.DictReader(f)))
        with (BASE / "overview529" / f"after529-{n}.csv").open() as f:
            queue = index(list(csv.DictReader(f)))
        assert queue.keys() <= matrix.keys()
        counts = Counter()
        for b, r in matrix.items():
            row = dict(bits=n, **{k: r[k] for k in FIELDS[1:]})
            claims_here = list(claims(source(row), r["rank"]))
            if b in queue:
                assert dict(bits=n, **queue[b]) == row and not r["square"]
                if not claims_here:
                    remaining.append(row)
            if claims_here:
                counts["all"] += 1
                counts["prior_squares"] += int(bool(r["square"]))
                counts["fresh"] += int(b in queue)
                hits.append(dict(row, after529=int(b in queue), square=int(bool(r["square"])),
                                 proofs=" ".join(f"{k}/{g}" for k, g in claims_here)))
        print(n, len(matrix), "tested,", len(queue), "in 529 queue,", dict(counts))
    assert len(remaining) + sum(r["after529"] for r in hits) == 3823
    yield "transfer", hits
    yield "remaining", remaining


def save(name, rows, write, *, dest=DEST):
    path = dest / (name+".csv")
    data = io.StringIO()
    out = csv.DictWriter(data, fieldnames=list(rows[0]), lineterminator="\n")
    out.writeheader()
    out.writerows(rows)
    content = data.getvalue().encode()
    if write:
        dest.mkdir(exist_ok=True, parents=True)
        path.write_bytes(content)
    elif path.read_bytes() != content:
        raise ValueError(path)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    write = parser.parse_args().write
    for name, rows in census():
        save(name, rows, write)
    for name, rows in transfer():
        save(name, rows, write)
    print("Tables", "written" if write else "match byte for byte")
