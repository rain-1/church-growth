"""Find certified recoveries in a saved frontier and prove positive tails."""
import csv
from pathlib import Path

import atlas
import blc
from families import app, drop, lam
import positive


def nonzero(t, depth=0):
    """Under an input binder, C_n (K X) Y reduces to X for n positive."""
    if isinstance(t, int):
        return t
    if lam(t):
        return (nonzero(t[0], depth + 1),)
    f, y = (nonzero(x, depth) for x in t)
    if app(f) and f[0] == depth and lam(f[1]) and 0 not in positive.free(f[1][0]):
        return drop(f[1][0])
    return f, y


def positive_tail(f):
    if lam(f) and not positive.free(f):
        return positive.search((nonzero(f[0]),))


def scan(path):
    with path.open() as src:
        for row in csv.DictReader(src):
            bits = row["program"]
            samples = list(row.values())[1:]
            for n, score in enumerate(samples):
                if score == "D" and any(s.isdigit() for s in samples[n+1:]):
                    f = blc.parse(bits)
                    if atlas.point(f, n, 450) != "D":
                        raise ValueError(bits)
                    proof = positive_tail(f)
                    yield bits, n, any(s.isdigit() for s in samples[:n]), proof
                    break


if __name__ == "__main__":
    for path in sorted(Path("results/exploratory").glob("scan*.csv")):
        for bits, n, internal, proof in scan(path):
            print(bits, n, "internal" if internal else "recovery",
                  proof["policy"] if proof else "sample")
