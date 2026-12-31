"""Replay the remaining four comparisons with Cascade (report 645)."""
import argparse
from pathlib import Path

import boundary644b
import survivor641
import even642
import frontier636
import frontier640
import square644
import gap643
from frontier614 import save

DEST = Path(__file__).parent / "results/round645"
METHODS = (("642-even", even642), ("643-gap", gap643))


def census():
    for name, rows in frontier636.census(
            prior=frontier640.DEST, pool=frontier636.DEST, methods=METHODS, sizes=(4, 17, 20, 3583)):
        if name == "transfer":
            assert not rows, "save any new transfers and update the larger pool"
        elif name == "remaining":
            assert len(rows) == 3583
        else:
            yield name, rows


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    write = parser.parse_args().write
    survivor641.check()
    square644.check()
    for n in range(14, 614, 6):
        boundary644b.check(n)
    for name, module in METHODS:
        module.check()
    for name, rows in census():
        save(name, rows, write, dest=DEST)
    print("Tables", "written" if write else "match byte for byte")
