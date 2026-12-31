"""Input-specific results on the two open unrestricted 37-bit comparisons."""
import argparse
import json

import blc
import boundary644b
import even647
import offsets646
from frontier636 import previous
from frontier645 import DEST
from mixed632 import SOURCE as SWAP_TERM
from ranges import program

SQUARE = even647.SOURCE
SWAP = blc.encode(SWAP_TERM)


def status(bits, n):
    """Report only proved facts. The W index is local to the swap only."""
    if type(n) is not int or n < 0:
        raise ValueError("Church input must be a nonnegative integer")
    if bits == SQUARE:
        outcome = even647.verdict(bits, n)
        if outcome == "unknown":
            outcome = boundary644b.verdict(bits, n)
        return {"source": outcome}
    result = {"source": "unknown"}
    if bits == SWAP and n >= 2:
        if n % 2:
            limit = offsets646.certified_levels(n) if n >= 11 else (n+3)//2
            result["finite_iterates_through_W"] = limit
            if n >= 11:
                result["W2_orbit_from_M"] = "repeated-numerical-returns-646"
        else:
            result["finite_iterates_through_W"] = 4
            if n >= 4:
                result["W2_orbit_from_M"] = "no-positive-step-numerical-649"
    return result


def last_hit(cutoff):
    """Last even input in the successful tail of 647, if present."""
    if type(cutoff) is not int or cutoff < 0:
        raise ValueError("cutoff must be a nonnegative integer")
    if cutoff < 10:
        return None
    return cutoff - (cutoff % 6 if cutoff % 6 < 4 else cutoff % 6 - 4)


def check():
    open37 = previous("open37", DEST)
    total37 = previous("total37", DEST)
    assert open37.keys() == {SQUARE, SWAP}
    assert open37.keys() & total37.keys() == {SWAP}
    for bits, row in open37.items():
        assert program(37, int(row["rank"])) == bits
    print("Unrestricted comparisons open:", len(open37))
    print("Total candidates:", len(total37), "overlap:", len(open37.keys() & total37.keys()))
    print("Square, n mod 6 in order:", [status(SQUARE, n)["source"] for n in range(12, 18)])
    print("Swap at 101:", status(SWAP, 101))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int, help="Church input")
    args = parser.parse_args()
    if args.n is None:
        check()
    elif args.n < 0:
        parser.error("negative input")
    else:
        print(json.dumps({row["rank"]: status(bits, args.n)
                          for bits, row in previous("open37", DEST).items()}, indent=2))
