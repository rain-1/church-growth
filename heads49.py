"""Report 426. Test the four head methods on the archived 45–50 frontier."""
from pathlib import Path
import csv
from collections import Counter
import sys
import multiprocessing as mp

from copies49 import prove as copies
from padding49 import prove as padding
from round49 import compile_blocks


def job(pair):
    b, folder = pair
    if folder not in sys.path:
        sys.path.insert(0, folder)
    import blc
    import optional_returns as opt
    import stack_induction as st
    for name, method in [("copies", copies), ("padding", padding)]:
        if result := method(b):
            return b, name, *result
    t = blc.parse(b)
    for name in ("lift", "block", "split"):
        p = st.lift(t) if name == "lift" else compile_blocks(t, name == "split")
        for d in (4, 2):
            try:
                result = opt.analyze(p, d, True, 2600)
            except RecursionError:
                continue
            if result:
                return b, name, d, result["tags"], result["calls"], result["empty"]


def main(folder):
    cases = []
    for n in range(45, 51):
        with (folder / f"results/halting/remaining{n}.csv").open() as stream:
            cases.extend(r["input"] for r in csv.DictReader(stream) if r["head"] == "unknown")
    if len(cases) != 4840 or len(set(cases)) != len(cases):
        raise ValueError("unexpected archive")
    print("blc", "method", "witness", sep="\t")
    stats = Counter()
    with mp.Pool(3) as pool:
        for answer in pool.imap(job, ((b, str(folder)) for b in cases), chunksize=8):
            if answer:
                b, name, *evidence = answer
                stats[len(b), name] += 1
                print(b, name, ",".join(map(str, evidence)), sep="\t", flush=True)
    print(stats, file=sys.stderr)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
