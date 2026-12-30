"""Measure the loss of existing proofs when one feature is removed."""
import argparse
import csv
from collections import Counter

import blc
from round514 import ROOT, RULES, publish

RESTRICTIONS = {
    "factory": ("factories", "recursive", "higher"),
    "alternate": ("lifting", "numeric", "probes", "trim"),
    "demand": ("delay",),
    "flow": ("after-first-policy",),
    "maps": ("wrap", "wheel"),
}


def retained(b, key, feature, proof):
    if key == "flow":
        # The policies run in order, stopping at first success.
        return proof.startswith("0-")
    if key == "demand":
        return RULES[key](b, depths=(0,))
    return RULES[key](b, **{feature: False})


def losses(write):
    rows = []
    for bits in range(38, 42):
        lost, only = Counter(), Counter()
        with (ROOT / "round514" / f"matrix{bits}.csv").open() as f:
            for row in csv.DictReader(f):
                b = blc.parse(row["program"])
                hits = [key for key in RULES if row[key]]
                for key in hits:
                    for feature in RESTRICTIONS[key]:
                        if not retained(b, key, feature, row[key]):
                            lost[key, feature] += 1
                            only[key, feature] += len(hits) == 1
        for key in RULES:
            for feature in RESTRICTIONS[key]:
                rows.append([bits, key, feature, lost[key, feature], only[key, feature]])
        print(bits, sum(only.values()), "losses counting overlaps", flush=True)
    publish("controls", ("bits", "method", "disabled", "lost", "lost_from_union"),
            rows, write)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    losses(parser.parse_args().write)
