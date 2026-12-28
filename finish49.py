"""Reconcile the exact-49-bit numeral searches. Reports 397–403.

Replay the finite checks before attaching the handwritten judgments. This
does not mechanically prove the induction arguments in the notes.
"""
import csv
import sys
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from functools import lru_cache
from pathlib import Path

import lower49
import middle49
import upper49
from literal49 import MELO
from residual49 import group
from verify_61 import M, closed, encode, parse, require

ROOT = Path(__file__).resolve().parent / "results"


def read(stem):
    with (ROOT / (stem + ".tsv")).open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def contains(t, u):
    return t == u or (isinstance(t, tuple) and any(contains(v, u) for v in t))


@lru_cache(None)
def avoiding(bits, depth, banned):
    """Count all terms omitting each numeral in banned at every position."""
    if bits < 2:
        return 0
    n = int(bits <= depth+1) + avoiding(bits-2, depth+1, banned)
    for left in range(2, bits-3):
        n += avoiding(left, depth, banned) * avoiding(bits-left-2, depth, banned)
    # A forbidden numeral has no proper forbidden subtree and is closed.
    return n - int(bits in banned)


def census():
    large = tuple(5*i+6 for i in range(3, 9))
    all_terms = avoiding(49, 0, ())
    two, other, union = [all_terms - avoiding(49, 0, omit)
                         for omit in ((16,), large, (16,)+large)]
    require((two, other) == (20628158, 972543), "census totals")
    common = two + other - union
    tail = read("runtime49_enum")
    require(len(tail) == len(set(r["blc"] for r in tail)) == 5444, "cutoffs")
    require(Counter(r["method"] for r in tail) == {
        "flow": 1718, "direct": 140, "bounded": 3544, "parallel": 3,
        "shared": 13, "strict": 19, "diagonal": 2, "stream": 1,
        "doubling": 1, "stable": 2, "padding": 1}, "large ledger")
    overlap = Counter(r["method"] for r in tail if contains(parse(r["blc"]), M))
    require(union == 21600213 and common == 488 and overlap == {"bounded": 8},
            "overlap")
    print("all", all_terms, "union", union, "intersection", common,
          "shared cutoffs", overlap, file=sys.stderr)
    d = sum(overlap[k] for k in ("flow", "strict", "diagonal", "stream"))
    failures = 37219 + 73 + 3 + 51 + 1740 - d
    print("no NF", failures, "smaller", union-failures-1, file=sys.stderr)
    events = read("runtime49")
    observed = defaultdict(set)
    for r in events:
        if int(r["literal_mask"]) == 0:
            observed[r["blc"]].add(int(r["index"]))
    require(len(events) == 4905 and len({r["blc"] for r in events}) == 1962, "probe")
    histogram = Counter(tuple(sorted(v)) for v in observed.values())
    require(histogram == {(2,): 21, (2, 4): 19, (2, 4, 8): 1,
                          (4,): 1, (4, 16): 1}, "runtime classes")


def main():
    data = read("residual49")
    words = [r["blc"] for r in data]
    require(len(set(words)) == 119 and words == [r["blc"] for r in read("literal49")],
            "matching source lists")
    require([r["blc"] for r in data if r["status"] == "reference"] == [MELO], "reference")
    reps = group(words)
    ids = {w: i for i, w in enumerate(words, 1)}
    todo = {}
    for i, r in enumerate(data, 1):
        w = r["blc"]
        t = parse(w)
        require(len(w) == 49 and closed(t) and encode(t) == w and contains(t, M), "source")
        require(reps[w] == r["representative"], "alias")
        if r["status"] == "open":
            todo[i] = ids[reps[w]]
    with redirect_stdout(sys.stderr):
        lower49.check()
        middle49.main()
    outcomes = dict(lower49.VERDICTS)
    notes = dict.fromkeys(outcomes, 398)
    for i in middle49.bodies():
        outcomes[i] = "below" if i == 44 else "diverges"
        notes[i] = 399
    for i, label in upper49.check().items():
        outcomes[i] = label
        notes[i] = 400 if i in upper49.BOUNDED else 401 if i in upper49.POWERS else 402
    require(len(todo) == 63 and set(todo.values()) == outcomes.keys(), "coverage")
    require(Counter(outcomes.values()) == {"below": 10, "diverges": 48}, "representatives")
    require(Counter(outcomes[j] for j in todo.values()) ==
            {"below": 12, "diverges": 51}, "sources")
    census()
    print("row", "representative_row", "full", "report", "blc", sep="\t")
    for i, j in todo.items():
        print(i, j, outcomes[j], notes[j], words[i-1], sep="\t")


if __name__ == "__main__":
    main()
