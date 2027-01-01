"""Recheck the 30–32-bit frontier with whole-answer tests only. Report 657."""
import csv
import gzip
from collections import Counter

import blc
import dag38
import early656
import size652
import tail_flow
import witnesses655
import word_budget33
from tier35 import simplify

OUT = size652.OUT


def classify(f, known):
    """Return a conclusion and the closed beta reduct used."""
    if f == witnesses655.PROGRAMS[32]:
        return "witness", "J", f
    terms = tuple(dict.fromkeys((simplify(f), f)))
    for t in terms:
        if blc.encode(t) in known:
            return "primitive", "archive-law", t
        if rule := early656.classify(t):
            return "primitive", "early-" + rule, t
    for t in terms:
        for i in (6, 7):
            if dag38.classify(t, i, 6, 2, 2000, 8) == "div":
                return "excluded", f"div-{i}", t
        if p := tail_flow.find((t, tail_flow.tail_input(5)), 3, 2500):
            return "excluded", f"flow-{p['k']}-{p['mode']}", t
    for t in terms:
        if family := word_budget33.full_size(t):
            return "below-square", family, t
    return "open", "unknown", terms[0]


def audit():
    with (OUT / "frontier.csv").open() as f:
        rows = list(csv.DictReader(f))
    need = {r["representative"] for r in rows}
    with gzip.open(size652.DATA / "programs.csv.gz", "rt") as f:
        known = {r["program"] for r in csv.DictReader(f)
                 if r["program"] in need and r["law"]}
    tally, output = Counter(), []
    for r in rows:
        bits, domain = r["program"], r["archived_domain"]
        f = blc.parse(bits)
        if r["representative"] != blc.encode(simplify(f)):
            raise ValueError(bits)
        status, rule, t = classify(f, known)
        if status == "excluded" and domain != "open":
            raise ValueError(("conflicting domain claims", r, rule))
        output.append((bits, domain, status, rule, blc.encode(t), r["term"]))
        tally[len(bits), status] += 1
    size652.write(OUT, "race32", "program,archived_domain,status,rule,proof_term,simplified_display", output)
    print("bits excluded primitive below-square witness open")
    for n in range(30, 33):
        print(n, *(tally[n, k] for k in ("excluded", "primitive", "below-square", "witness", "open")))
    print("Methods", dict(sorted(Counter(r[3] for r in output).items())))


if __name__ == "__main__":
    audit()
