"""Growth overlay on the original 41–44-bit open strict frontiers. Notes 176–181."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import sys

import blc
import blocks_bound
from blocks_bound import named
import ranges
from symbolic import D, app, lam
from tier35 import simplify


# Only forward simplifications are used. A common reduct transfers the
# literal answer at every input without an eta or extensionality assumption.
PATTERNS = {
    named(r"\m.(\b.b b b) (m (\a\c.c a m)) m"): ("yes", "own-builder", ""),
    named(r"\m.(\b.b b (b (b b))) (\a\c.c m a)"): ("no", "tower-parity", 2),
    named(r"D (\a\b.a b a (\c.b) Z)"): ("yes", "odd-identity", ""),
    named(r"D (\a\b.b (a (\c.a)) (b b) b)"): ("no", "demanded-copy", 2),
    named(r"D (\a\b.b b (a (\c.a)) b b)"): ("yes", "self-powers", ""),
    named(r"D (\a\b.b a (\c.Z) (a a))"): ("yes", "zero-square", ""),
    named(r"D (\a\b.b (a b a) (a b a))"): ("conditional", "paired-height", ""),
}
MATCH = {simplify(f): result for f, result in PATTERNS.items()}


def clock(f):
    """Recognize D F with F a b = (a b)^[r] a, any r >= 1."""
    if not (app(f) and f[0] == D and lam(f[1]) and lam(f[1][0])):
        return None
    t = f[1][0][0]
    count = 0
    while app(t) and t[0] == (1, 0):
        t = t[1]
        count += 1
    if t == 1 and count:
        return count


def classify(f):
    # Simplify a duplicated argument before expanding the diagonal too.
    # Both paths consist exclusively of forward beta steps.
    candidates = [f]
    if app(f):
        candidates.append(tuple(map(simplify, f)))
    for v in dict.fromkeys(candidates):
        g = simplify(v)
        if g in MATCH:
            return MATCH[g]
        for u in (v, g):
            r = clock(u)
            if r:
                return "conditional", f"linear-clock-{r}", ""
            rejection = blocks_bound.rejection(u)
            if rejection:
                return "no", *rejection
    for v in dict.fromkeys(candidates):
        rule = blocks_bound.certificate(v)
        if rule:
            return "conditional", rule, ""
    return "open", "", ""


def overlay(bits):
    path = Path("results") / str(bits) / "frontier.csv"
    with path.open() as stream:
        for record in csv.DictReader(stream):
            b = record["program"]
            if len(b) != bits or ranges.rank(b) != int(record["rank"]):
                raise ValueError(f"mismatched source rank {record['rank']}")
            yield (bits, record["rank"], b, *classify(blc.parse(b)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", action="store_true", help="write the full overlay to stdout")
    args = parser.parse_args()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if args.csv:
        writer.writerow("bits rank program status rule counterexample".split())
    for bits in range(41, 45):
        rows = list(overlay(bits))
        if args.csv:
            writer.writerows(rows)
        else:
            print(bits, dict(Counter(r[3] for r in rows)))


if __name__ == "__main__":
    main()
