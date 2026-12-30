"""Rebuild exactly 35 bits in scratch space, retaining earlier lookup inputs."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import census37
import close37
import frontier37
import partial37
import screen37


def compare(d):
    def check(name, rows, keys):
        old = census37.read(name)
        for actual, expected in zip(rows, old, strict=True):
            if any(str(actual[k]) != expected[k] for k in keys):
                raise ValueError((name, actual, expected))
        print(name, len(rows), "match", *keys)

    check("counts35", census37.read("counts35", d), ("method", "count"))
    check("screen35", census37.read("screen35", d), ("rank", "program", "rep"))
    for name in ("bounds35", "rivals35", "extra35"):
        rows = census37.read(name, d)
        check(name, rows, ("rank", "program", "bound"))
    finished = [census37.finish(r) for r in rows if r["bound"] != "low"]
    keys = ("program", "bound")
    if [(r["program"], r["bound"]) for r in finished] != [
            (r["program"], r["bound"]) for r in census37.read("frontier")
            if r["bits"] == "35"]:
        raise ValueError("frontier35")
    print("frontier35", len(finished), "match", *keys)


def replay():
    with TemporaryDirectory() as work:
        d = Path(work)
        for module in (screen37, partial37, frontier37, close37):
            with patch.object(module, "OUT", d):
                module.run(35, 2 if module is screen37 else 1)
        compare(d)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("replay needs assertions")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--compare", type=Path, help="check an existing scratch run")
    args = cli.parse_args()
    if args.compare is None:
        replay()
    else:
        compare(args.compare)
