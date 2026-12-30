"""Produce the public open lists and account for every old candidate. See note 501."""
import argparse
from collections import Counter
import csv
import gzip
import io

import blc
import graph505
import ranges
import tri506
import refine501
from finish501 import group
from partial29 import display
from sweep501 import OUT, residual495

FIELDS = ["bits", "old_open", "deep", "follow", "graph", "guard", "frame",
          "transport", "fixed", "retry", "wide", "refine", "triangular", "open"]
KINDS = {"head", "screen", "tail", "lookup"}


def export(name, data, write):
    path = OUT/name
    if write:
        path.write_text(data.getvalue())
    elif path.read_text() != data.getvalue():
        raise ValueError(path)


def sheet(header):
    data = io.StringIO()
    out = csv.writer(data, lineterminator="\n")
    out.writerow(header)
    return data, out


def proofs(n):
    rows = {}
    with gzip.open(OUT/f"extra{n}.csv.gz", "rt") as f:
        for k,r in zip(graph505.candidates(n), csv.DictReader(f), strict=True):
            if r["rank"] != str(k) or k in rows:
                raise ValueError((n,k,r))
            rows[k] = r["method"].split("|")
    return rows


def count(n, write):
    old = set(residual495.ranks(n))
    tally = Counter(bits=n, old_open=len(old))
    if n > 38:
        with (OUT/f"deep{n}.csv").open() as f:
            after = int(next(csv.DictReader(f))["open"])
        with gzip.open(OUT/f"follow{n}.csv.gz", "rt") as f:
            seen = set()
            for row in csv.DictReader(f):
                k = int(row["rank"])
                if k not in old or k in seen:
                    raise ValueError(k)
                seen.add(k)
                if row["method"] != "open":
                    tally["follow"] += 1
        if len(seen) != after:
            raise ValueError(n)
        tally["deep"] = len(old)-after
    proofs_by_rank = proofs(n)
    graphs = graph505.load(n)
    wide = graph505.load(n, True)
    refined = refine501.load(n)
    if {k for k, labels in proofs_by_rank.items() if "graph" in labels} != graphs.keys():
        raise ValueError("graph coverage")
    base = {k for k, labels in proofs_by_rank.items() if labels == ["open"]}
    if (wide.keys() | refined.keys()) - base:
        raise ValueError("unexpected extra proof")
    clocks = tri506.load(n)
    if clocks - (base-wide.keys()-refined.keys()):
        raise ValueError("overlapping clocks")
    if n == 38:
        with gzip.open(residual495.OUT/"observations38.csv.gz", "rt") as f:
            next(f)
            hits = {int(r[0]):max((int(x) for x in r[1:] if x.isdigit()),default=-1)
                    for r in csv.reader(f)}
        matrix, record = sheet(["rank","program","term","observed_max","graph_cap",
                                "guard","frame","transport","wide_cap","refinement","credited"])
    data, out = sheet(["rank","program","term"])
    for k, labels in proofs_by_rank.items():
        name = group(labels[0])
        if name in KINDS:
            name = "retry"
        if k in wide:
            name = "wide"
        elif k in refined:
            name = "refine"
        elif k in clocks:
            name = "triangular"
        if name not in FIELDS[4:]:
            raise ValueError(name)
        tally[name] += 1
        if name == "open" or n == 38:
            s = ranges.program(n,k)
            row = [k,s,display(blc.parse(s))]
            if name == "open":
                out.writerow(row)
            if n == 38:
                tags = {group(l):l for l in labels}
                view = ":".join(map(str,refined[k])) if k in refined else ""
                record.writerow([*row,hits[k],graphs[k][2] if k in graphs else "",
                                 tags.get("guard",""),tags.get("frame",""),tags.get("transport",""),
                                 wide[k][2] if k in wide else "",view,name])
    if sum(tally[key] for key in FIELDS[2:]) != len(old):
        raise ValueError(tally)
    if n == 38:
        export("matrix38.csv",matrix,write)
    export(f"open{n}.csv",data,write)
    return [tally[key] for key in FIELDS]


def run(write=False):
    data, out = sheet(FIELDS)
    rows = [count(n,write) for n in range(38,42)]
    out.writerows(rows)
    print(data.getvalue(),end="")
    print("total",*(sum(col) for col in list(zip(*rows))[1:]))
    export("summary.csv",data,write)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    run(p.parse_args().write)
