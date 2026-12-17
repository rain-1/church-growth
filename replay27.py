"""Replay historical holdouts with named proof rules."""
import csv
from pathlib import Path
import sys

import atlas
import blc
import domains
import positive


def resolve(bits):
    f = blc.parse(bits)
    proof = positive.search(f)
    cert = domains.cutoff(f)
    if proof and not cert and isinstance(atlas.point(f, 0), int):
        return "total", "", proof["rule"]
    if cert and not proof:
        k, rule = cert
        if all(isinstance(atlas.point(f, i), int) for i in range(k)):
            return ("mixed" if k else "nowhere"), k, rule
    raise ValueError(bits)


def rows(path=Path("results/frontier27.csv")):
    with path.open() as src:
        for row in csv.DictReader(src):
            bits = row["program"]
            yield bits, *resolve(bits)


if __name__ == "__main__":
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["program", "status", "first_failure", "rule"])
    out.writerows(rows(Path(sys.argv[1])) if len(sys.argv) > 1 else rows())
