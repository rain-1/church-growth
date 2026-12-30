"""Join the 41-bit exclusions without changing either incoming census."""
import argparse
import csv
from collections import Counter
from pathlib import Path

import blc
import counters571
import middle569
import tail568
import zero572
from sieve561 import rank

BASE = Path(__file__).parent / "results"
FIELDS = ["bits", "rank", "program", "previous", "operand", "relay", "domain", "proof"]
PATH = BASE / "choice574" / "decisions.csv"


def methods(t):
    return (zero572.classify(t), tail568.classify(t),
            middle569.classify(t) or counters571.classify(t))


def decisions():
    with (BASE / "choice565" / "decisions.csv").open() as f:
        seen = set()
        for row in csv.DictReader(f):
            t = blc.parse(row["program"])
            key = len(row["program"]), rank(t)
            assert key == (int(row["bits"]), int(row["rank"])) and key not in seen
            seen.add(key)
            a, b, d = methods(t)
            old = row["proof"]
            proof = old if old != "open" else d or b or a or "open"
            yield dict(bits=str(key[0]), rank=str(key[1]), program=row["program"],
                       previous=old, operand=a or "", relay=b or "", domain=d or "",
                       proof=proof)


def main(save=False):
    results = list(decisions())
    new = [r for r in results if r["previous"] == "open"]
    with (BASE / "choice565" / "remaining.csv").open() as f:
        assert [r["program"] for r in new] == [r["program"] for r in csv.DictReader(f)]
    assert len(new) == 7 and len(results) == 501
    for row in new:
        print(row["rank"], *(row[k] or "-" for k in ("operand", "relay", "domain")))
    for size in ("40", "41"):
        block = [r for r in results if r["bits"] == size]
        print(size, len(block), {k: sum(bool(r[k]) for r in block)
                                 for k in ("operand", "relay", "domain")})
    print("New first proofs", dict(Counter(r["proof"] for r in new)))
    assert not any(r["proof"] == "open" for r in results)
    if save:
        PATH.parent.mkdir(exist_ok=True)
        with PATH.open("w") as f:
            w = csv.DictWriter(f, fieldnames=FIELDS, lineterminator="\n")
            w.writeheader()
            w.writerows(results)
    else:
        with PATH.open() as f:
            assert list(csv.DictReader(f)) == results
        print("Replayed", len(results), "rows. None open.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--save", action="store_true")
    main(args.parse_args().save)
