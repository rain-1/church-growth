"""Cross-check a later local Lambweh snapshot without changing its ledgers."""
from collections import Counter
import csv
from pathlib import Path
import sys


def load(path):
    with open(path) as f:
        return list(csv.DictReader(f))


def overlap(directory):
    rows = {r["input"]: r for k in range(47, 51)
            for r in load(Path(directory)/f"remaining{k}.csv")}
    counts = Counter()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("input", "head", "goal", "first", "acyclic"))
    for r in load("results/semantic-bench.csv")+load("results/semantic-deep.csv"):
        key = r["input"]
        if not (r["panel"].startswith("open") and r["first"]):
            continue
        if key not in rows:
            counts["absent"] += 1
            continue
        ref = rows[key]
        if "diverge" in (ref["head"], ref["full"]):
            raise ValueError(f"verdict conflict {key}")
        if ref["full"] == "unknown":
            counts[len(key), ("finite" if r["acyclic"] else "extra") if "acyclic" in r else "deep"] += 1
            counts[ref["head"]] += 1
            writer.writerow((key, ref["head"], ref["full_goal"], r["first"], r.get("acyclic", "unmeasured")))
    print(counts, file=sys.stderr)


if __name__ == "__main__":
    overlap(sys.argv[1])
