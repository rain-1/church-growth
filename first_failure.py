"""Replay the totality census and maximize the first undefined input."""
from collections import Counter
import csv
from pathlib import Path

import atlas
import blc
import domains
import positive


def delayed(numeral_term):
    """Given a closed representation of C_m, first fail at m+2."""
    return atlas.append_dup((numeral_term, atlas.K))


def verify(path=Path("results/atlas.csv")):
    counts = Counter()
    residual = []
    with path.open() as src:
        for row in csv.DictReader(src):
            bits = row["program"]
            f = blc.parse(bits)
            if len(bits) > 25 or blc.encode(f) != bits:
                raise ValueError(bits)
            counts[bits] += 1
            if row["status"] == "total":
                proof = positive.attempt(f, row["positive_policy"], 3000)
                zero = atlas.point(f, 0)
                if (not proof or proof["judgments"] != int(row["judgments"])
                        or not isinstance(zero, int) or str(zero) != row["0"]):
                    raise ValueError(bits)
            else:
                cert = domains.cutoff(f)
                if cert is None:
                    raise ValueError("no domain proof for " + bits)
                k, rule = cert
                if row["status"] != ("mixed" if k else "nowhere"):
                    raise ValueError(bits)
                for i in range(k):
                    if not isinstance(atlas.point(f, i), int):
                        raise ValueError(bits)
                residual.append((bits, k, rule))
    if (len(counts) != sum(blc.count("bits", n) for n in range(4, 26))
            or max(counts.values()) != 1):
        raise ValueError("incomplete or duplicate coverage")
    return residual


if __name__ == "__main__":
    rows = verify()
    with Path("results/failures.csv").open("w") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(["program", "first_failure", "rule"])
        w.writerows(rows)
    for size in range(4, 26):
        cases = [(k, b) for b, k, _ in rows if len(b) <= size]
        if cases:
            best = max(k for k, _ in cases)
            print(size, best, "ties", sum(k == best for k, _ in cases))
    f = delayed((atlas.grow(1), atlas.numeral(3)))
    print("Delayed example", len(blc.encode(f)), blc.encode(f))
