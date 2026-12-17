"""Print programs missing a domain proof at one exact size."""
import argparse
import csv
import sys

import atlas
import blc
import domains
import gaps
import positive


def unresolved(bits):
    for f in blc.generate("bits", bits):
        if positive.search(f) and isinstance(atlas.point(f, 0), int):
            continue
        if domains.cutoff(f) or gaps.recognize(f) is not None or gaps.recovery(f):
            continue
        yield f


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("bits", type=int)
    args = cli.parse_args()
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["program", *range(6)])
    for f in unresolved(args.bits):
        out.writerow([blc.encode(f), *(atlas.point(f, n, 450) for n in range(6))])
