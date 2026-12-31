"""Replay the remaining five comparisons with Cascade (report 640)."""
import argparse
from pathlib import Path

import descent637
import fixed638
import frontier636
import gap639
from frontier614 import save

DEST = Path(__file__).parent / "results/round640"
METHODS = (("638-fixed", fixed638), ("639-gap", gap639))


def census():
    for name, rows in frontier636.census(
            prior=frontier636.DEST, methods=METHODS, sizes=(5, 18, 21, 3583)):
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
    descent637.check()
    for name, module in METHODS:
        module.check()
    for name, rows in census():
        save(name, rows, write, dest=DEST)
    print("Tables", "written" if write else "match byte for byte")
