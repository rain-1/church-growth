"""Replay the remaining 36-bit comparisons from reports 599 through 606.

Checks syntax, coverage and arithmetic of the leader table, with the frozen
597 archive as input. Run frontier597.py to replay the previous passes.
"""
import argparse
from collections import Counter
import csv
import io
from pathlib import Path

import applications601
import blc
from blocks_bound import named
import fixed599
from partial29 import display
import ranges
import returns602
import wide600

BASE = Path(__file__).parent / "results"
DEST = BASE / "round606"
FIXED = {fixed599.source(k): k for k in fixed599.BODIES}
DELAY = named(r"\m.m (\a.a (\b\c.c b a)) (\a.m)")
A = named(r"\m.m (\a.a (\b\c.c b m)) I")
FIELDS = ("bits", "rank", "program", "term")


def read(path, size=36):
    with (BASE / path).open() as f:
        return [r for r in csv.DictReader(f) if int(r["bits"]) == size]


def source(row):
    t = blc.parse(row["program"])
    assert ranges.program(int(row["bits"]), int(row["rank"])) == row["program"]
    assert display(t) == row["term"]
    return t


def index(rows):
    by_program = {r["program"]: r for r in rows}
    assert len(by_program) == len(rows)
    return by_program


def classify(t):
    if t in FIXED:
        yield 599, "fixed-" + str(FIXED[t]), "below-L"
    if grade := wide600.prove(t):
        if t in wide600.CASES:
            method = "lemma-" + str(wide600.CASES[t])
        elif arity := wide600.calls(t):
            method = "guarded-" + str(arity)
        else:
            assert wide600.bounded(t)
            method = "requested"
        yield 600, method, grade
    if rule := applications601.prove(t):
        yield 601, "update-" + str(rule), "below-L"
    if note := returns602.prove(t):
        family = returns602.rule(t)
        if family:
            assert family == note
        yield (note, ("clock-" if family else "lemma-") + str(returns602.CASES.get(t, note)),
               "below-B" if note == 605 else "below-L")


def queues():
    summary, = read("round488/summary.csv")
    part = tuple(int(summary[k]) for k in ("below_L", "wide", "resets", "open"))
    assert part == (11148410, 27, 1, 214)
    assert sum(part) == ranges.size(36) == int(summary["total"])
    assert sum(map(ranges.size, range(4, 37))) == 24325850
    delay, = [r for r in read("partial37/frontier.csv") if r["bound"] == "delay"]
    assert source(delay) == DELAY and delay["rank"] == "8556106"

    matrix = index(read("round597/matrix.csv"))
    assert matrix.keys() == index(read("round488/open.csv")).keys()
    assert Counter(r["bound"] for r in matrix.values()) == {
        "below-L": 170, "computable": 10, "?": 34}
    opened = index(read("round597/open.csv"))
    assert opened == {b: r for b, r in matrix.items() if r["bound"] != "below-L"}
    eligible = index(read("round488/total.csv"))
    wide = {b: r for b, r in eligible.items() if r["bound"] == "wide"}
    assert len(wide) == part[1] and wide.keys().isdisjoint(matrix)
    assert delay["program"] not in (wide | matrix)
    candidates = index(read("round597/total36.csv"))
    assert candidates.keys() == (eligible.keys() & opened.keys()) | wide.keys()
    assert len(candidates) == 63 and len(candidates.keys() & opened.keys()) == 36
    for b, row in candidates.items():
        ref = (wide if b in wide else opened)[b]
        assert row == {k: ref[k] for k in (*FIELDS, "bound")}
    return opened | wide, candidates


def ledger():
    queue, candidates = queues()
    rows = []
    for r in sorted(queue.values(), key=lambda row: int(row["rank"])):
        t = source(r)
        (note, method, grade), = classify(t)
        assert (grade == "cross-B") == (t == A)
        rows.append(dict({k: r[k] for k in FIELDS}, before=r["bound"],
                         total_candidate=int(r["program"] in candidates),
                         note=note, method=method, after=grade))
    assert Counter(r["note"] for r in rows) == {
        599: 12, 600: 35, 601: 12, 602: 9, 603: 1, 604: 1, 605: 1}
    assert Counter(r["after"] for r in rows) == {
        "below-L": 66, "below-B": 4, "cross-B": 1}
    assert {int(r["rank"]) for r in rows if r["after"] == "below-B"} == {
        9493113, 9680144, 10179538, 10182659}
    assert next(r for r in rows if r["after"] == "cross-B")["rank"] == "8761854"
    print("Through 36:", 24325850, "sources. Open and total union:", len(rows))
    for label in ("?", "computable", "wide"):
        print(label, dict(Counter(r["after"] for r in rows if r["before"] == label)))
    print("Total candidates:", dict(Counter(r["after"] for r in rows if r["total_candidate"])))
    return rows


def depths(n):
    """Complete iterations relative to T for D/Delay and L for B/A on a tail."""
    latest = n - n % 6
    shifted = n - (n-4) % 6
    d = dict(D=latest//3-1, Delay=(shifted-1)//3-1,
             B=latest//3-1, A=(shifted-4)//3)
    assert d["A"] == wide600.depth(n)
    return d


def leaders():
    rows = []
    for r in range(6):
        # Subtract the slope 2j, which increases by 2 with every period.
        d = depths(60+r)
        assert depths(66+r) == {k: v+2 for k, v in d.items()}
        assert d["D"] == d["B"] and d["Delay"] == d["A"]
        assert abs(d["A"]-d["B"]) == 1
        high = sorted(("D", "Delay"), key=d.get, reverse=True)
        low = sorted(("B", "A"), key=d.get, reverse=True)
        rows.append(dict(residue=r, first=high[0], second=high[1],
                         third=low[0], fourth=low[1], total_first=low[0],
                         **{k+"_offset": v-20 for k, v in d.items()}))
    return rows


def next_size():
    rows = read("round597/open.csv", 37)
    opened = index(rows)
    matrix = index(read("round597/matrix.csv", 37))
    assert len(opened) == 130
    assert opened == {b: r for b, r in matrix.items() if r["bound"] in ("?", "computable")}
    assert Counter(r["bound"] for r in rows) == {"?": 103, "computable": 27}
    for r in rows:
        assert not list(classify(source(r))), r
    print("37 bits: 0 direct matches on 130 open comparisons")

    # The earlier wide bounds exclude a win over Clock but may still beat P.
    eligible = index(read("round488/total.csv", 37))
    wide = {b: r for b, r in eligible.items() if r["bound"] == "wide"}
    assert len(wide) == 46 and wide.keys().isdisjoint(matrix)
    assert {matrix[b]["rank"] for b in eligible.keys() - wide.keys() - opened.keys()
            if matrix[b]["bound"] != "below-L"} == {"17240150", "17253322"}
    # Note 490 excludes 17240150 by odd divergence. 17253322 is P itself.
    hits, total = [], []
    for b, r in eligible.items():
        if b not in wide and b not in opened:
            continue
        info = {k: r[k] for k in FIELDS}
        proof = list(classify(source(r)))
        if proof:
            (note, method, grade), = proof
            assert note == 600 and grade in ("below-B", "below-L")
            hits.append(dict(info, note=note, method=method, after=grade))
        else:
            total.append(dict(info, bound="wide" if b in wide else opened[b]["bound"]))
    assert {r["rank"] for r in hits} == {"15744976", "17231290", "18677940"}
    assert Counter(r["bound"] for r in total) == {"wide": 43, "?": 82, "computable": 21}
    print("37 bits: 3 of 46 wide comparisons improved,", len(total), "possible total rivals")
    return [{k: r[k] for k in (*FIELDS, "bound")} for r in rows], hits, total


def publish(name, rows, write):
    path = DEST / (name + ".csv")
    data = io.StringIO()
    out = csv.DictWriter(data, fieldnames=list(rows[0]), lineterminator="\n")
    out.writeheader()
    out.writerows(rows)
    content = data.getvalue().encode()
    if write:
        DEST.mkdir(exist_ok=True, parents=True)
        path.write_bytes(content)
    elif path.read_bytes() != content:
        raise ValueError(path)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    write = parser.parse_args().write
    publish("ledger36", ledger(), write)
    publish("leaders", leaders(), write)
    opened, hits, candidates = next_size()
    publish("open37", opened, write)
    publish("transfers37", hits, write)
    publish("total37", candidates, write)
    print("Tables", "written" if write else "match byte for byte")
