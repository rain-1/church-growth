"""Report 432. Compare finite and signed recursive proofs at the same limits."""
from collections import Counter
import csv
import json
from multiprocessing import Pool
from pathlib import Path
import sys

from composition_pilot import check, family
from semantic_check import replay
from semantic_types import attempts
from verify_61 import parse, require

HEADER = ("panel", "input", "reference", "first", "acyclic", "recursive", "bytes")


def panel(folder):
    h = folder / "results" / "halting"

    def read(path):
        with path.open() as stream:
            yield from csv.DictReader(stream)

    for k, w in family(61):
        yield "composition", check(k, w), str(k)+" "+w
    for row in read(folder/"results"/"ranks"/"types.csv"):
        yield "ranks", row["input"], row["rank"]
    for row in read(h/"normal.csv"):
        yield "normal", row["input"], "halt"
    for size in range(45, 51):
        for row in read(h/f"remaining{size}.csv"):
            if row["full"] == "unknown":
                yield "open"+str(size), row["input"], row["head"]


def recipe(w, stats):
    return "/".join(map(str, (w["passes"], stats["context"], w["proof"]["kind"],
                              stats["variables"], sum(stats["cycles"]))))


def trial(item):
    panel_name, bits, reference = item
    first = finite = recursive = ""
    length = ""
    for w, stats in attempts(parse(bits)):
        label = recipe(w, stats)
        if not first:
            first = label
            wire = json.dumps(w, separators=(",", ":"))
            length = len(wire)
            replay(bits, json.loads(wire))
            if panel_name.startswith("open"):
                require(reference in ("halt", "unknown"), "conflict with head verdict")
        if stats["cycles"]:
            recursive = recursive or label
        else:
            finite = label
            break
    return *item, first, finite, recursive, length


def summarize(rows):
    counts = Counter()
    for tag, _, _, first, finite, rec, _ in rows:
        counts[tag, "checked"] += 1
        counts[tag, "finite"] += bool(finite)
        counts[tag, "extra"] += bool(first and not finite)
        counts[tag, "recursive first"] += bool(first and rec == first)
    for tag in sorted({k for k, _ in counts}):
        print(tag, {key: counts[tag, key] for key in ("checked", "finite", "extra",
                                                       "recursive first")}, file=sys.stderr)


if __name__ == "__main__":
    folder = Path(sys.argv[1]).resolve()
    data = list(panel(folder))
    with Pool(int(sys.argv[2]) if len(sys.argv)>2 else 1) as pool:
        result = list(pool.imap(trial, data, chunksize=12))
    summarize(result)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(HEADER)
    writer.writerows(result)
