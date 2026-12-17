"""Partial output-size functions of closed BLC programs on Church inputs."""
import argparse
import csv
from collections import Counter
from pathlib import Path

import blc
import domains
import gaps
import normal_size
import positive


def numeral(n):
    if n < 0:
        raise ValueError("negative numeral")
    body = 0
    for _ in range(n):
        body = 1, body
    return ((body,),)


DUP = ((0, 0),)
OMEGA = DUP, DUP
I = (0,)
K = ((1,),)


def diagonal(f):
    """For closed f, lambda n. n f n."""
    if positive.free(f):
        raise ValueError("open iterator")
    return (((0, f), 0),)


def grow(level):
    if level < 0:
        raise ValueError("negative level")
    f = DUP
    for _ in range(level):
        f = diagonal(f)
    return f


def append_dup(seed):
    if positive.free(seed):
        raise ValueError("open seed")
    return (((0, ((0, DUP),)), seed),)


# Closed Church arithmetic. SUB m n = n PRED m.
STEP = (((0, (1, 3)),),)  # under n f x, lambda g h. h (g f)
PRED = ((((((2, STEP), (1,)), I),),),)
SUB = ((((0, PRED), 1),),)
TRUE = K
FALSE = numeral(0)
ZERO = (((0, (FALSE,)), TRUE),)


def except_at(bound):
    """If bound normalizes to C_k, the result diverges exactly at k."""
    if positive.free(bound):
        raise ValueError("open bound")
    left = ZERO, ((SUB, 0), 1)
    right = ZERO, ((SUB, 1), 0)
    body = ((left, ((right, OMEGA), I)), I)
    return ((body,),), bound


def point(f, n, limit=3000):
    term = f, numeral(n)
    try:
        return normal_size.stack(term, limit).bits
    except (normal_size.Limit, RecursionError):
        if blc.run(term, limit=120, nodes=3000).status in ("loop", "pump"):
            return "D"
        return "?"


def classify(f, upto=4):
    b = gaps.recognize(f)
    if b is not None:
        return [blc.encode(f), "mixed", "", "", *[gaps.size(b, n) for n in range(upto + 1)]]
    if gaps.recovery(f):
        return [blc.encode(f), "mixed", "", "", "D", *[5*n+6 for n in range(1, upto + 1)]]
    proof = positive.search(f)
    values = [point(f, n) for n in range(upto + 1)]
    assert not (proof and "D" in values[1:])
    domain = None if proof else domains.cutoff(f)
    if domain:
        k, _ = domain
        for i in range(k, len(values)):
            if isinstance(values[i], int):
                raise AssertionError("conflicting domain proofs")
            values[i] = "D"
        status = "mixed" if k else "nowhere"
    elif proof and isinstance(values[0], int):
        status = "total"
    elif "D" in values:
        status = "mixed" if proof or any(type(v) == int for v in values) else "non-total"
    else:
        status = "open"
    return [blc.encode(f), status, proof["policy"] if proof else "",
            proof["judgments"] if proof else "", *values]


def census(bits, upto, folder, pool=None):
    from functools import partial
    evaluate = partial(classify, upto=upto)
    folder.mkdir(parents=True, exist_ok=True)
    with (folder / "atlas.csv").open("w") as out, (folder / "summary.csv").open("w") as stats:
        write = csv.writer(out, lineterminator="\n").writerow
        summary = csv.writer(stats, lineterminator="\n").writerow
        labels = ["total", "nowhere", "mixed", "non-total", "open"]
        write(["program", "status", "positive_policy", "judgments", *range(upto + 1)])
        summary(["bits", "count", *labels])
        for size in range(4, bits + 1):
            counts = Counter()
            terms = blc.generate("bits", size)
            rows = pool.imap(evaluate, terms, chunksize=128) if pool else map(evaluate, terms)
            for row in rows:
                write(row)
                counts[row[1]] += 1
            assert sum(counts.values()) == blc.count("bits", size)
            summary([size, sum(counts.values()), *[counts[k] for k in labels]])
            print(size, dict(counts), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bits", type=int, default=29)
    cli.add_argument("--upto", type=int, default=4)
    cli.add_argument("--output", type=Path, default=Path("results"))
    cli.add_argument("--program", help="inspect one closed BLC program")
    cli.add_argument("--jobs", type=int, default=1, help="parallel census workers")
    args = cli.parse_args()
    if args.jobs < 1:
        cli.error("use at least one worker")
    if args.upto < 0 or args.bits < 4:
        cli.error("use nonnegative inputs and at least four bits")
    if args.program:
        print(classify(blc.parse(args.program), args.upto))
    elif args.jobs > 1:
        from multiprocessing import Pool
        with Pool(args.jobs) as pool:
            census(args.bits, args.upto, args.output, pool)
    else:
        census(args.bits, args.upto, args.output)
