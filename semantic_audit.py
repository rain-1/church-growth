"""Report 432. Replay positives, check source identity and compare finite calls."""
import csv
from collections import Counter
import gzip
import json
from pathlib import Path
import sys

from semantic_bench import panel, recipe
from semantic_check import replay
from semantic_types import attempts
from verify_61 import parse, require


def ledger(folder):
    with open("results/semantic-bench.csv") as f:
        rows = list(csv.DictReader(f))
    require([(r["panel"], r["input"], r["reference"]) for r in rows] == list(panel(folder)),
            "wrong panels")
    return rows


def pack(rows, path):
    with gzip.GzipFile(path, "wb", mtime=0) as f:
        for r in rows:
            if r["first"]:
                w, stats = next(attempts(parse(r["input"])))
                require(recipe(w, stats) == r["first"], "different first witness")
                f.write((json.dumps(w, separators=(",", ":"))+"\n").encode())


def audit(rows, path, folder):
    sys.path.insert(0, str(folder))
    import blc
    import call_table
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("panel", "input", "first", "calls", "work"))
    counts = Counter()
    with gzip.open(path) as f:
        for r in rows:
            tag, bits, first = r["panel"], r["input"], r["first"]
            if first:
                raw = next(f)
                require(len(raw) == int(r["bytes"])+1, "proof length")
                w = json.loads(raw)
                stats = replay(bits, w)
                stats["context"] = int(first.split("/")[1])
                require(recipe(w, stats) == first, "proof mismatch")
                counts[tag, "checked"] += 1
            if tag != "composition" and not (first and tag.startswith("open")):
                continue
            t = blc.parse(bits)
            p = call_table.search(t, False, 20000)
            if p:
                require(call_table.validate(t, p), "call table")
                require(not first or p["rule"] == "finite_calls", "verdict conflict")
            rule = p["rule"] if p else "unknown"
            counts[tag, "typed" if first else "miss", rule] += 1
            writer.writerow((tag, bits, first, rule, p["work"] if p else ""))
        require(f.read() == b"", "extra witness")
    for item in sorted(counts):
        print(*item, counts[item], file=sys.stderr)


if __name__ == "__main__":
    folder = Path(sys.argv[1]).resolve()
    rows = ledger(folder)
    path = "results/semantic-proofs.jsonl.gz"
    if "--pack" in sys.argv:
        pack(rows, path)
    audit(rows, path, folder)
