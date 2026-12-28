"""Report 414. Check two new root tables on every remaining comparison."""
from collections import Counter
from itertools import product
import csv
from pathlib import Path
import sys

from check_feedback49 import read
from eager49 import TABLES as OLD, compile_table, prefix
from verify_61 import require, encode, step

TABLES = (
    "0000022200230323",
    "0000000005757577050074770570757707677777017345670500777707777777",
)


def admissible(n):
    columns = [(0,)*n]
    for top in range(1, n):
        choices = range(n) if top == n-1 else (0, top)
        for mids in product(choices, repeat=n-2):
            columns.append((0, *mids, top))
    for rest in product(columns, repeat=n-1):
        m = ((0,)*n, *rest)
        yield "".join(str(v) for row in zip(*m) for v in row)


def minimal():
    bodies = {r["row"]: prefix(r["blc"])[0] for r in read("probe49")
              if r["row"] in ("31", "279")}
    require(len(bodies) == 2, "probe IDs")
    for n in range(2, 5):
        cnt = Counter()
        for i, code in enumerate(admissible(n), 1):
            test = compile_table(code)
            for k, t in bodies.items():
                if test(t):
                    cnt[k] += 1
        require(i == {2: 2, 3: 36, 4: 15625}[n], "table enumeration")
        require(cnt == ({"31": 6} if n == 4 else {}), "minimum")
        print(n, i, cnt, file=sys.stderr)


def check(b, checks):
    p = prefix(b)
    if p is None:
        return
    t, path = p
    for j in range(9):
        if len(encode(t)) > 1000:
            break
        for i, proof in enumerate(checks, 1):
            if proof(t):
                return path.strip("-") + "h"*j or "-", i
        if len(t) == 1:
            break
        t = step(t)


def main(lamb):
    src = lamb / "results/halting/remaining49.csv"
    with src.open() as inp:
        pending = {r["input"] for r in csv.DictReader(inp) if r["full"] == "unknown"}
    require(len(pending) == 2341, "frontier")
    old = {r["blc"] for r in read("transfer49")}
    require(old <= pending and len(old) == 89, "previous transfer")
    pending -= old
    open_sets = {stem: {r["blc"] for r in read("bridge49")
                        if r["family"] == stem and r["score"] == "open"}
                 for stem in ("feedback49", "wrapper49")}
    panel = set.union(pending, *open_sets.values())
    minimal()
    answers = {}
    for family, library in (("410", OLD), ("414", TABLES)):
        checks = list(map(compile_table, library))
        solved = {b: q for b in sorted(panel) if (q := check(b, checks))}
        for name, group in [("frontier", pending), *open_sets.items()]:
            print(family, name, len(group), Counter(i for b, (_, i) in solved.items() if b in group),
                  file=sys.stderr)
        require(not answers.keys() & solved.keys(), "comparison overlap")
        answers.update({b: (family, *q) for b, q in solved.items()})
    require(len(answers) == 32 and answers.keys() <= pending, "new proofs")
    probe = {r["blc"]: r["row"] for r in read("probe49")}
    require({probe[b] for b in answers if b in probe} == {"31", "279"}, "probe transfer")
    print("blc", "prefix", "report", "table", "probe", sep="\t")
    for b, (family, path, i) in sorted(answers.items()):
        print(b, path, family, i, probe.get(b, "-"), sep="\t")


if __name__ == "__main__":
    require(len(sys.argv) == 2, "path to Lambweh")
    main(Path(sys.argv[1]))
