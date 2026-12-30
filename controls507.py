"""Which archived successes survive a restriction of the proof language?"""
import argparse
from collections import Counter
import csv

import blc
import clear511
from fold499 import U as universal
import odd37
import orbit510
import peel508
import residue509
from round507 import ROOT, RULES, publish
from screen37 import simplify


def control(b, row):
    """Test ablations only where the full method has a proof."""
    terms = tuple(dict.fromkeys((b, simplify(b))))
    out = []
    if row["peel"]:
        if any(peel508.search(t, compile_words=False) for t in terms):
            out.append("no_compiler")
        if any(peel508.search(t, stacks=False) for t in terms):
            out.append("no_stacks")
    if row["phase"]:
        label = residue509.control(b)
        if not label:
            raise ValueError(row)
        out.append(label)
    if row["orbit"]:
        if any(orbit510.analyze(b, w, counters=False) for w in (False, True)):
            out.append("basic_orbit")
    if row["clear"]:
        if any(clear511.analyze((t, clear511.N), templates=False) for t in terms):
            out.append("no_templates")
    if row["strip"] and any(odd37.reject(t) for t in terms):
        out.append("old_strip")
    return out


def run(write):
    for key, rule in RULES.items():
        if rule(universal):
            raise ValueError(f"{key} accepted the universal positive control")
    columns = ("no_compiler", "no_stacks", "stationary", "cycle", "split",
               "basic_orbit", "no_templates", "old_strip")
    results = []
    for n in range(38, 42):
        counts = Counter()
        with (ROOT / "round507" / f"matrix{n}.csv").open() as stream:
            for row in csv.DictReader(stream):
                if not any(row[k] for k in RULES):
                    continue
                labels = control(blc.parse(row["program"]), row)
                if "split" in labels:
                    print("split", n, row["rank"], row["term"])
                counts.update(labels)
        results.append([n, *(counts[k] for k in columns)])
        print(*results[-1], flush=True)
    publish("controls", ("bits", *columns), results, write)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    run(parser.parse_args().write)
