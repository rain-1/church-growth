"""Report 412. Extra proofs for the 53 original feedback questions of 406."""
import csv
from collections import Counter
from pathlib import Path
import sys

import clock49
from eager49 import TABLES, compile_table, prefix
from linear49 import zero
from verify_61 import encode, parse, require, step
from wrapper49 import late

ROOT = Path(__file__).resolve().parent


def classify(j, b, checks):
    import call_table
    if j == 70:
        require(clock49.check() == "P(x) I", "clock family")
        return "diverges", "clock", "-"
    if pair := prefix(b):
        u, path = pair
        for k in range(9):
            if len(u) == 1 or len(encode(u)) > 1000:
                break
            for i, check in enumerate(checks, 1):
                if check(u):
                    return "diverges", "table-" + str(i), (path.strip("-") + "h"*k or "-")
            u = step(u)
    t = parse(b)
    result = late(t)
    if result:
        return (*result, "-")
    x = zero(t)
    p = call_table.search(x, False, 20000)
    if p:
        require(call_table.validate(x, p), "call table")
        require(p["rule"] in ("finite_calls", "cyclic_calls"), "call rule")
        status = "below" if p["rule"] == "finite_calls" else "diverges"
        return status, p["rule"], "-"
    return "open", "-", "-"


def main(lambweh):
    from contextlib import redirect_stdout
    sys.path.insert(0, str(lambweh.resolve()))
    checks = list(map(compile_table, TABLES))
    with (ROOT / "results/probe49.tsv").open() as stream:
        todo = [(int(r["row"]), r["blc"]) for r in csv.DictReader(stream, delimiter="\t")
                if r["method"] == "open"]
    require(len(todo) == 53, "roster")
    print("row", "blc", "full", "method", "prefix", sep="\t")
    counts = Counter()
    for j, b in todo:
        with redirect_stdout(sys.stderr):
            result = classify(j, b, checks)
        counts[result[0]] += 1
        print(j, b, *result, sep="\t", flush=True)
    print(counts, file=sys.stderr)


if __name__ == "__main__":
    sys.setrecursionlimit(4000)
    require(len(sys.argv) == 2, "path to Lambweh")
    main(Path(sys.argv[1]))
