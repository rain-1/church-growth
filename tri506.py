"""Integrate triangular operators with the frame grammar. Report 506."""
import csv
import argparse
import io
from collections import Counter

import blc
import frames502 as fr
import graph505
import ranges
import refine501
from partial29 import display
from sweep501 import OUT, screen37


def contains(t):
    return type(t) != int and (fr.triangular(t) or any(map(contains,t)))


def prove(b):
    if fr.open_term(b):
        raise ValueError("expected closed program")
    for j,t in enumerate(dict.fromkeys((b, screen37.simplify(b)))):
        if contains(t):
            verdict = fr.search((t,fr.N),1000,clocks=True)
            if verdict and verdict != "frame-shape":
                return f"{j}-{verdict}"


def load(n):
    with (OUT/f"tri{n}.csv").open() as f:
        return {int(row["rank"]) for row in csv.DictReader(f)}


def run(n, write):
    path = OUT/f"tri{n}.csv"
    other = graph505.load(n,True).keys() | refine501.load(n).keys()
    table = io.StringIO()
    out = csv.writer(table,lineterminator="\n")
    out.writerow(["rank","program","term","rule"])
    counts = Counter()
    for k in graph505.candidates(n,True):
        if k not in other:
            s = ranges.program(n,k)
            b = blc.parse(s)
            if rule := prove(b):
                # Compare at the exact same budget on the same representation.
                original = b if rule.startswith("0-") else screen37.simplify(b)
                if fr.search((original,fr.N),1000,clocks=False):
                    raise ValueError(("baseline also proves", n,k))
                out.writerow([k,s,display(b),rule])
                counts[rule] += 1
    if write:
        path.write_text(table.getvalue())
    elif path.read_text() != table.getvalue():
        raise ValueError(path)
    print(n, counts, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    for n in range(38,42):
        run(n,args.write)
