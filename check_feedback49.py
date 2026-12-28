"""Cross-checks for the feedback ledgers and strict tables. Reports 407–412."""
from collections import Counter
import csv
from pathlib import Path
import sys

from eager49 import TABLES, compile_table, prefix, relevant
from flip49 import wrapper
from hits49 import A, D, I
from linear49 import arity
from literal49 import MELO
from tick_census import Budget, contexts, normalize
from verify_61 import closed, encode, parse, require, step

ROOT = Path(__file__).resolve().parent


def read(stem):
    with (ROOT / "results" / (stem + ".tsv")).open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def check_tables():
    controls = []
    for n in range(2, 24):
        for t in contexts(n, 0, 0):
            if relevant(t):
                try:
                    normalize(t, 500)
                except (Budget, RecursionError):
                    continue
                controls.append(t)
    require(controls, "no controls")
    omega = D, D
    eraser = (I,), omega
    require(not relevant(eraser) and normalize(eraser) == I, "erasure")
    require(any(compile_table(s)(omega) for s in TABLES), "missed Omega")
    for s in TABLES:
        check = compile_table(s)
        require(not check(eraser) and not any(check(t) for t in controls), "false positive")
    try:
        compile_table("000110111")
    except ValueError:
        pass
    else:
        raise ValueError("invalid table accepted")
    print("small positive normalizations", len(controls))


def check_results():
    old, early, later = read("hits49"), read("probe49"), read("feedback49")
    require(len(old) == 43 and old[13]["blc"] == A and old[13]["full"] == "diverges", "relay")
    require(len(early) == 326 and len(later) == 53, "rosters")
    require({r["blc"] for r in old}.isdisjoint(r["blc"] for r in early), "probe overlap")
    checks = list(map(compile_table, TABLES))
    verdicts = {}
    for r in early:
        if r["method"] != "open":
            verdicts[r["blc"]] = "below" if r["method"] == "shared" else "diverges"
    for r in later:
        b = r["blc"]
        require(b not in verdicts and early[int(r["row"])-1]["blc"] == b, "probe IDs")
        if r["method"].startswith("table-"):
            t = parse(b)
            for op in r["prefix"].strip("-"):
                if op == "p":
                    require(len(t) == 1 and closed(t[0]), "binder")
                    t = t[0]
                else:
                    require(op == "h", "step")
                    t = step(t)
            require(checks[int(r["method"][6:])-1](t), "probe proof")
        verdicts[b] = r["full"]
    require(Counter(verdicts.values()) == {"diverges": 247, "below": 33, "open": 46}, "totals")
    transfer = read("eager49")
    require(len(transfer) == len({r["blc"] for r in transfer}) == 1467, "transfer count")
    for r in transfer:
        t, path = prefix(r["blc"])
        require(path == r["prefix"] and checks[int(r["table"])-1](t), "transfer proof")
        require(verdicts.get(r["blc"]) != "below", "probe contradiction")
    wrappers = read("wrapper49")
    require(len(wrappers) == len({r["blc"] for r in wrappers}) == 10093, "wrapper count")
    unresolved = set()
    for r in wrappers:
        b, goal = r["blc"], r["reduct"]
        t = parse(b)
        require(len(b) == 49 and closed(t) and t == wrapper(t[1][0][1][1]), "wrapper")
        if r["full"] == "open":
            require(not arity(t[1][0][1][1]), "linear residual")
            unresolved.add(goal)
        if r["method"].startswith("table-"):
            v = step(parse(goal))
            require(checks[int(r["method"][6:])-1](v), "wrapper proof")
        if verdicts.get(b) in ("diverges", "below"):
            require(r["full"] in (verdicts[b], "open"), "wrapper contradiction")
    require([r["blc"] for r in wrappers if r["full"] == "reference"] == [MELO], "reference")
    require(len(unresolved) == 217 and sum(r["full"] == "open" for r in wrappers) == 346, "frontier")
    print("all ledgers agree")


if __name__ == "__main__":
    sys.setrecursionlimit(4000)
    check_tables()
    check_results()
