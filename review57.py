"""Report 477. Join completed readbacks and the handwritten case proofs.

python3 -BO review57.py > /tmp/review57.tsv
The handwritten routes are declarations. Run the separate replay checks as well.
"""
import csv
from collections import Counter
from pathlib import Path
import sys

from last57 import WordCounter
from second57 import rows
from verify_61 import require

ROOT = Path(__file__).parent
PROOFS = {
    "471-first": (1, 3, 4, 6, 7, 8),
    "471b-second": (2,),
    "472-second": (9, 10, 11, 12, 13, 14, 15),
    "472b-multiset": (5,),
    "473-third": tuple(range(16, 24)),
    "474-lengths": (24, 25, 26, 28, 30),
    "475-growth": (27, 29),
}


def main():
    route = {i: doc for doc, ids in PROOFS.items() for i in ids}
    require(sorted(route) == list(range(1, 31)) and sum(map(len, PROOFS.values())) == 30,
            "partition")
    for doc in list(PROOFS)+["476-weights"]:
        require((ROOT/"reports"/(doc+".md")).is_file(), "missing argument")
    with (ROOT/"results"/"weight57.tsv").open() as f:
        scores = list(csv.DictReader(f, delimiter="\t"))
    exact = {int(r["row"]): r for r in scores}
    require(len(scores) == len(exact) == 121, "score table")
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    out.writerow(["row", "bits", "rule", "source", "status", "nf_bits", "report"])
    counts = Counter()
    items = list(rows())
    require(len(items) == 352 and set(exact) <= set(range(1, 353)), "input table")
    for i, row in enumerate(items, 1):
        size = int(row["bits"])
        require((size == 57) == (i in route), "scope")
        doc = route.get(i, "")
        state = "unknown"
        result = ""
        if doc:
            state = "no_full_nf" if doc == "475-growth" else "normalizes_below_w218"
        if i in exact:
            score = exact[i]
            require(all(row[k] == score[k] for k in ("bits", "rule")), "wrong score row")
            require(state != "no_full_nf", "contradiction")
            result = int(score["nf_bits"])
            require(0 < result < 10**227, "length comparison")
            state = "normalizes_below_w218"
            doc = doc or "476-weights"
        if i == 25:
            result = WordCounter(i).launch()[1]
        if i == 26:
            result = 20+5*2**31
        if i == 28:
            result = "19+5*2^524288"
        counts[size, state] += 1
        out.writerow([i, size, row["rule"], row["source"], state, result, doc or "-"])
    require(counts[57, "normalizes_below_w218"] == 28 and counts[57, "no_full_nf"] == 2,
            "57 status")
    require([counts[i, "unknown"] for i in range(58, 61)] == [27, 76, 107], "residual")
    print(sorted(counts.items()), file=sys.stderr)


if __name__ == "__main__":
    sys.setrecursionlimit(5000)
    main()
