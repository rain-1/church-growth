"""Reconcile the 43 runtime hits without a literal numeral >=2. Reports 404 and 407."""
import csv
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

import literal49
import orbit49
import runtime49
from linear49 import zero
from verify_61 import app, closed, encode, parse, require

ROOT = Path(__file__).resolve().parent
I, Z, D = (1,), ((1,),), ((1, 1),)
TRIPLE = (app(1, 1, 1),)
A = "0100010110101000000101110100101110000111100011010"
# Under x, abbreviation for lambda f. x (lambda y. f (f y)).
COMP = ((2, ((2, (2, 1)),)),)


def families():
    out = {}
    for i, t in {
        2: app(1, I, COMP),
        3: (COMP, app(1, I, 1)),
        4: app(1, I, COMP, 1),
        5: app(1, I, 1, COMP),
        6: app(1, I, (1, COMP)),
        7: (1, app(1, I, COMP)),
        30: (COMP, app(1, Z, 1)),
        31: app(1, Z, 1, COMP),
    }.items():
        body = (TRIPLE if i == 2 else D, (t,))
        out[i] = (body,) if i <= 7 else body
    out[29] = D, ((app(2, app(2, I, 2), ((2, (2, 1)),)),),)
    x = (3, I)
    for i, t in enumerate([app(x, 2, (2, 1)), (x, (2, (2, 1))),
                           (2, app(x, 2, 1)), (2, (x, (2, 1))),
                           (2, (2, (x, 1)))], 35):
        out[i] = D, ((1, ((2, (t,)),)),)
    u = ((app(2, (2, (3, (2,)))),),)
    out[43] = D, ((1, (1, (1, u))),)
    return out


def words():
    events = defaultdict(set)
    with (ROOT / "results/runtime49.tsv").open() as f:
        for r in csv.DictReader(f, delimiter="\t"):
            if not int(r["literal_mask"]):
                events[r["blc"]].add(int(r["index"]))
    require(len(events) == 43, "probe roster")
    return dict(enumerate(sorted(events), 1)), events


def main(lambweh):
    sys.path.insert(0, str(lambweh.resolve()))
    import normal_size
    rows, events = words()
    terms = {i: parse(b) for i, b in rows.items()}
    for i, t in terms.items():
        require(len(rows[i]) == 49 and closed(t) and encode(t) == rows[i], "source")
        todo = [t]
        while todo:
            u = todo.pop()
            require(u not in runtime49.NUMERALS, "unexpected literal")
            if isinstance(u, tuple):
                todo.extend(u)
    out = {}
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "flow"
        subprocess.run(["g++", "-std=c++17", "-O3", lambweh / "lazy_flow.cc",
                        "-o", exe], check=True)
        left = set(literal49.flow(exe, list(rows.values()), 3000, (2, 3, 4)))
    for i, t in terms.items():
        if rows[i] not in left:
            out[i] = "diverges", "flow", "-"
            continue
        mode, cost = runtime49.solve(t)
        if cost:
            out[i] = "below", "actions-"+mode, "-"
            continue
        if orbit49.prove(t):
            out[i] = "below", "orbit", "-"
            continue
        try:
            bits = normal_size.trees(zero(t), limit=300000 if i == 8 else 30000).bits
        except (normal_size.Limit, RecursionError):
            continue
        require(0 < bits < 2**60, "size")
        out[i] = "below", "shared", bits
    require(set(rows)-out.keys() == set(families()) | {14}, "residuals")
    from contextlib import redirect_stdout
    import relay49
    require(rows[14] == A == relay49.BITS, "case A")
    with redirect_stdout(sys.stderr):
        relay49.replay()
    out[14] = "diverges", "407-relay", "-"
    for i, t in families().items():
        require(terms[i] == t, ("template", i))
        if i == 2:
            q = 1
            for _ in range(8):
                q = 4*q*q
            require(q == 2**510, "word repetitions")
            out[i] = "below", "word", "-"
        elif i == 43:
            out[i] = "below", "392-E", 9*(2**24-1)+19
        else:
            rule = ("392-B" if i == 29 else "392-C" if i == 31 else
                    "collision" if i >= 35 else "word")
            out[i] = "diverges", rule, "-"
    counts = Counter(r[0] for r in out.values())
    require(counts == {"below": 22, "diverges": 21}, "totals")
    print(counts, file=sys.stderr)
    print("row", "blc", "detected", "full", "method", "exact_bits_if_used", sep="\t")
    for i, b in rows.items():
        print(i, b, ",".join(map(str, sorted(events[b]))), *out[i], sep="\t")


if __name__ == "__main__":
    sys.setrecursionlimit(5000)
    require(len(sys.argv) == 2, "pass the Lambweh directory")
    main(Path(sys.argv[1]))
