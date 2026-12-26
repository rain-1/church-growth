"""Audit the fixed-row ceiling through 40 bits. Notes 169–172.

A proof label is a reference to a mathematical argument, not a proof term.
This is a read-only overlay on the original strict-numeral census.
"""
import csv
import gzip
import sys
from collections import Counter
from pathlib import Path

import blc
import blocks_bound
import ranges
import round17
import tier35

RESULTS = Path("results")
LEDGER = RESULTS / "ordinal40.csv"
FIRST = {"direct", "reduction", "cycle"}
# Exhaustive list, so an unfamiliar new classifier cannot silently inherit a bound.
GROUPS = {
    "arithmetic": """direct reduction cycle index dag residue erase closed-I
        stack raw-stack transport peel strip bury reload reload-pair alternating identity
        history long-K tower-self left-positive left-K list-probe trail-K zero-projection
        descending wrappers peel-I append-I long-append tower-restart erase-last suffix
        fold-4-2""",
    "tables": """carrier observations automaton raw-automaton powers nested-powers
        residue-powers pair-map pairs pair-I maps balanced double-copy memory""",
    "levels": """rank ranks rank-I rank-Z rank-N levels right-depth long-clock word-I word""",
    "earlier": "transfer",
}
OLD = {r: group for group, rules in GROUPS.items() for r in rules.split()}
NEW = set("""drain-rank drain-weight drain-partial levels actions hybrid mixed observations
    pull-observe pull-levels orbit-weight source-pairs source-boxes stages words""".split())


def rows(path):
    with path.open() as stream:
        yield from csv.DictReader(stream)


def census(n):
    """Match the byte histogram and every exceptional rank to the old ledgers."""
    root = RESULTS / str(n)
    summary, = rows(root / "summary.csv")
    labels = {int(r["byte"]): r for r in rows(root / "labels.csv")}
    with gzip.open(root / "strict.bin.gz") as stream:
        data = stream.read()
    assert len(data) == ranges.size(n) == int(summary["programs"])
    counts = Counter(data)
    assert counts == {i: int(r["programs"]) for i, r in labels.items()}
    stats, bounds = Counter(), Counter()
    for i, count in counts.items():
        v, rule = labels[i]["always"], labels[i]["proof"]
        stats[v] += count
        if v == "yes":
            bounds[OLD[rule]] += count
    assert stats == {k: int(summary[k]) for k in ("yes", "no", "open")}
    assert sum(bounds.values()) == stats["yes"]
    seen, pending = set(), []
    extra = Counter()
    direct = Counter()
    for r in rows(root / "resolutions.csv"):
        pos, b, rule = int(r["rank"]), r["program"], r["proof"]
        assert pos not in seen and len(b) == n and ranges.rank(b) == pos
        seen.add(pos)
        assert all(labels[data[pos]][k] == r[k] for k in ("always", "proof", "input"))
        extra[data[pos]] += 1
        if r["always"] == "open":
            pending.append(r)
        elif r["always"] == "yes":
            f = blc.parse(b)
            if rule == "transfer":
                g = tier35.simplify(f)
                assert len(r["detail"]) <= 38
                assert tier35.simplify(blc.parse(r["detail"])) == g
            key = blocks_bound.certificate(f)
            if key:
                direct[key] += 1
    assert len(seen) == int(summary["initial_open"])
    for i, c in counts.items():
        if labels[i]["always"] == "yes" and labels[i]["proof"] not in FIRST:
            assert extra[i] == c
    assert len(pending) == stats["open"]
    assert [(r["case"], r["program"]) for r in pending] == [
        (r["case"], r["program"]) for r in rows(root / "frontier.csv")
    ]
    return stats, bounds, direct, pending


def check(r, db):
    f = blc.parse(r["program"])
    g = tier35.simplify(f)
    t, method, rule = r["strict"], r["method"], r["rule"]
    p = tuple(map(int, r["parameters"].split()))
    if method == "bound":
        return (t == "conditional" and not p and not r["input"]
                and blocks_bound.certificate(f) == rule)
    k = int(r["input"])
    if method == "refute":
        return t == "no" and not p and blocks_bound.rejection(f) == (rule, k)
    if method == "closed":
        import round19
        return (t == "no" and p and p[0] == int("1" + r["program"], 2)
                and round19.proves(db, g, t, rule, k, p))
    if method == "replay":
        if t != "no" and not (t == "yes" and rule in NEW):
            return False
        return round17.proves(g, t, rule, k, p)
    return False


def audit(db):
    records = list(rows(LEDGER))
    results = {}
    for n in (39, 40):
        stats, bounds, direct, pending = census(n)
        print(n, "inherited", dict(bounds), "overlap", dict(direct), flush=True)
        methods, totals = Counter(), Counter()
        for case in pending:
            r = records.pop(0)
            assert int(r["bits"]) == n
            assert all(case[k] == r[k] for k in ("rank", "case", "program"))
            assert check(r, db), r
            methods[r["method"]] += 1
            totals[r["strict"]] += 1
        assert totals.total() == stats["open"]
        print(n, "frontier", dict(methods), dict(totals), flush=True)
        results[n] = stats, totals
    assert not records
    return results


def classify(bits):
    """Only the new sufficient tests. No archive or lookup needed."""
    f = blc.parse(bits)
    failure = blocks_bound.rejection(f)
    if failure:
        rule, n = failure
        return f"not strict at input {n} ({rule})"
    bound = blocks_bound.certificate(f)
    if bound:
        return f"fixed-row upper bound if strict ({bound})"
    return "unsupported"


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    if sys.argv[1:]:
        for bits in sys.argv[1:]:
            try:
                print(bits, classify(bits))
            except ValueError as exc:
                raise SystemExit(f"Invalid BLC {bits!r} ({exc})") from exc
        raise SystemExit(0)

    import round19
    sys.setrecursionlimit(5000)
    with round19.index() as db:
        audit(db)
