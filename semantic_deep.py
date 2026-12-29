"""Report 432. A second search on baseline misses, plus the 69 wrappers."""
import csv
import gzip
import json
from multiprocessing import Pool
import sys

from check_feedback49 import read
from semantic_bench import recipe
from semantic_check import replay
from semantic_types import attempts
from verify_61 import parse, require


def misses():
    with open("results/semantic-bench.csv") as f:
        rows = list(csv.DictReader(f))
    for r in rows:
        if not r["first"] and (r["panel"].startswith("open") or r["panel"] == "composition"):
            yield r["panel"], r["input"], r["reference"]
    for r in read("segments-open49"):
        yield "wrapper", r["blc"], r["row"]


def trial(item):
    tag, bits, ref = item
    for w, stats in attempts(parse(bits), contexts=(2, 1, 0), budget=20000):
        require(not tag.startswith("open") or ref in ("halt", "unknown"), "head conflict")
        return (*item, recipe(w, stats)), json.dumps(w, separators=(",", ":"))
    return None


def audit():
    with open("results/semantic-deep.csv") as f:
        rows = list(csv.reader(f))[1:]
    targets = set(misses())
    with gzip.open("results/semantic-deep.jsonl.gz") as f:
        for tag, bits, ref, first in rows:
            targets.remove((tag, bits, ref))
            w = json.loads(next(f))
            stats = replay(bits, w)
            stats["context"] = int(first.split("/")[1])
            require(recipe(w, stats) == first, "replay")
        require(not f.read(), "unused proofs")
    print("checked", len(rows), file=sys.stderr)


if __name__ == "__main__":
    if len(sys.argv)>1:
        with Pool(int(sys.argv[1])) as pool, \
                gzip.GzipFile("results/semantic-deep.jsonl.gz", "wb", mtime=0) as f, \
                open("results/semantic-deep.csv", "w") as ledger:
            out = csv.writer(ledger, lineterminator="\n")
            out.writerow(("panel", "input", "reference", "first"))
            wins = 0
            for i, win in enumerate(pool.imap(trial, misses(), chunksize=8), 1):
                if win:
                    row, proof = win
                    out.writerow(row)
                    f.write((proof+"\n").encode())
                    wins += 1
                if i%500 == 0:
                    print(i, wins, file=sys.stderr)
    audit()
