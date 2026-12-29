"""Recheck successful weighted results using the older exact shared evaluator."""
import csv
from pathlib import Path
import sys

from normal_size import Limit, trees
from second57 import rows
from test_weight57 import zero
from verify_61 import parse, require


def compare():
    with (Path(__file__).parent / "results" / "weight57.tsv").open() as f:
        scores = {int(r["row"]): int(r["nf_bits"]) for r in csv.DictReader(f, delimiter="\t")}
    for cap in (35000, 240000):
        done = set()
        for i, row in enumerate(rows(), 1):
            if i not in scores:
                continue
            try:
                b = trees(zero(parse(row["source"])), limit=cap).bits
            except (Limit, RecursionError):
                continue
            require(b == scores[i], f"length mismatch on row {i}")
            done.add(i)
        print(cap, len(done), sorted(set(scores)-done))


if __name__ == "__main__":
    sys.setrecursionlimit(4000)
    compare()
