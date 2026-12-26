"""Strict Church census through 41 bits. See reports/213-finish41.md.

Read-only overlay. Recheck the residual sources against both prior ledgers.
An unrecognized term has no decision, including after any search timeout.
"""
import argparse
from collections import Counter
import csv
import gzip
from pathlib import Path
import sys

import blc
import epsilon
import erase41
import finish41
import finish41b
import loop41
import mutual41
import polymorphic
import ranges
import spiral41
import strict39
import strict40special
import strict_reversal
from tier35 import simplify

RESULTS = Path("results")
METHODS = (strict39, strict40special, strict_reversal, finish41, finish41b,
           mutual41, spiral41, loop41, erase41)
FAILURE = {
    **strict39.FAILURE, **strict_reversal.FAILURE, **finish41b.FAILURE,
    "eta-spine-2": 2, "rotation-7": 7, "six-rows-3": 3,
    "turn-6": 6, "marked-reversal-7": 7,
    "clock-one": 1, "tower-builder-three": 3,
    "permanent-pair-at-two": 2, "delayed-self-application": 2,
    "erased-step-no-projection": 0,
}
FIELDS = "bits rank case program prior strict method rule input".split()


def decisions(t):
    """Independent application of the new methods to a closed source."""
    for method in METHODS:
        result = method.prove(t)
        if result is None:
            continue
        status, rule = result
        witness = ""
        if status == "no":
            if rule.startswith("clock-one-binder-"):
                witness = int(rule.rsplit("-", 1)[1])
            else:
                witness = FAILURE[rule]
        elif status != "yes":
            raise ValueError(result)
        yield status, method.__name__, rule, witness


def classify(t):
    answers = list(decisions(t))
    if len({v for v, *_ in answers}) > 1:
        raise ValueError(f"disagreement on {blc.encode(t)}: {answers}")
    return answers[0] if answers else None


def rows(name):
    with (RESULTS / name).open() as stream:
        yield from csv.DictReader(stream)


def sources(bits):
    """Check a bijection of the old overlay with the exceptional source list."""
    early = bits in (39, 40)
    path = "ordinal40.csv" if early else "race41.csv"
    records = [r for r in rows(path) if int(r["bits"]) == bits]
    frontier = list(rows(f"{bits}/frontier.csv"))
    original = {r["program"]: r for r in frontier}
    if len(original) != len(frontier):
        raise ValueError(f"duplicate {bits}-bit source")
    for r in records:
        program, rank = r["program"], int(r["rank"])
        old = original.pop(program, None)
        if (old is None or len(program) != bits or ranges.rank(program) != rank
                or ranges.program(bits, rank) != program
                or (old["case"] != r["case"] if early else int(old["rank"]) != rank)):
            raise ValueError(f"mismatched {bits}-bit source at {rank}")
        prior = r["strict" if early else "status"]
        if prior not in ("yes", "no", "open", "conditional"):
            raise ValueError(prior)
        yield bits, rank, r.get("case", ""), program, prior
    if original:
        raise ValueError(f"unmatched sources at {bits} bits")


def audit(bits, transfer=False):
    """Return old + new counts and the new proof references alone."""
    summary, = rows(f"{bits}/summary.csv")
    counts = Counter({k: int(summary[k]) for k in ("yes", "no")})
    data = list(sources(bits))
    total = int(summary["programs"])
    if (int(summary["bits"]) != bits or total != ranges.size(bits)
            or len(data) != int(summary["open"]) or sum(counts.values()) + len(data) != total):
        raise ValueError(f"inconsistent census at {bits} bits")
    overlay = []
    for src in data:
        if src[-1] in ("yes", "no"):
            counts[src[-1]] += 1
            continue
        result = classify(blc.parse(src[3]))
        if result is None:
            if not transfer:
                raise ValueError(f"unresolved {bits}-bit rank {src[1]}")
            counts["open"] += 1
        else:
            counts[result[0]] += 1
            overlay.append((*src, *result))
    return counts, overlay


def templates():
    """Compare direct ordinal-template matches with new theorem matches."""
    for bits in (39, 40, 41):
        tried, hits = 0, Counter()
        for _, _, _, program, prior in sources(bits):
            if prior in ("yes", "no"):
                continue
            t = blc.parse(program)
            tried += 1
            for name, u in (("original", t), ("simplified", simplify(t))):
                for mod in (epsilon, polymorphic):
                    if mod.recognize(u) is not None:
                        hits[name, mod.__name__] += 1
        yield bits, tried, hits


def check_bytes(bits):
    """Match the histogram and the actual open ranks in the packed census."""
    labels = {int(r["byte"]): r for r in rows(f"{bits}/labels.csv")}
    histogram = Counter()
    opened = {i for i, label in labels.items() if label["always"] == "open"}
    pending = set()
    offset = 0
    with gzip.open(RESULTS / str(bits) / "strict.bin.gz") as stream:
        while chunk := stream.read(1024 * 1024):
            histogram.update(chunk)
            for code in opened:
                marker = bytes([code])
                pos = chunk.find(marker)
                while pos != -1:
                    pending.add(offset + pos)
                    pos = chunk.find(marker, pos + 1)
            offset += len(chunk)
    if histogram != {i: int(label["programs"]) for i, label in labels.items()}:
        raise ValueError(f"{bits}-bit byte histogram")
    if offset != ranges.size(bits) or pending != {r[1] for r in sources(bits)}:
        raise ValueError(f"{bits}-bit open ranks")
    summary, = rows(f"{bits}/summary.csv")
    totals = Counter()
    for i, count in histogram.items():
        totals[labels[i]["always"]] += count
    if totals != {key: int(summary[key]) for key in ("yes", "no", "open")}:
        raise ValueError(f"{bits}-bit archived totals")
    return offset, len(pending)


def lookup(program):
    """Layer the two passes on the historical ranges.lookup result, 39–44 bits."""
    bits = len(program)
    if bits not in range(39, 45):
        raise ValueError("archive lookup is available from 39 through 44 bits")
    rank, status, rule, value = ranges.lookup(program)
    if status != "open":
        return rank, status, rule, value
    path = "ordinal40.csv" if bits <= 40 else "race41.csv"
    record, = (r for r in rows(path) if r["program"] == program)
    if int(record["rank"]) != rank:
        raise ValueError("rank mismatch")
    prior = record.get("strict", record.get("status"))
    if prior in ("yes", "no"):
        return rank, prior, record["rule"], record.get("input", record.get("counterexample"))
    if prior not in ("conditional", "open"):
        raise ValueError(prior)
    answer = classify(blc.parse(program))
    if answer is None:
        return rank, "open", record["rule"], ""
    status, _, rule, witness = answer
    return rank, status, rule, str(witness)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", action="store_true", help="write only new decisions")
    parser.add_argument("--transfer", action="store_true", help="try 42–44 bits instead")
    parser.add_argument("--archive", action="store_true", help="check the 39–41 byte ledgers")
    parser.add_argument("--lookup", action="store_true", help="include archived proofs on queries")
    parser.add_argument("--templates", action="store_true", help="test ordinal recognizers")
    parser.add_argument("program", nargs="*", help="query the new rules on closed BLC")
    args = parser.parse_args()
    if args.program:
        for program in args.program:
            if args.lookup:
                print(program, *lookup(program))
            else:
                print(program, classify(blc.parse(program)) or "unknown")
        return
    if args.archive:
        for bits in (39, 40, 41):
            print(bits, "(bytes, original open)", check_bytes(bits))
        return
    if args.templates:
        for bits, tried, hits in templates():
            print(bits, tried, "tested, direct matches", dict(hits))
        return
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if args.csv:
        writer.writerow(FIELDS)
    for bits in ((42, 43, 44) if args.transfer else (39, 40, 41)):
        counts, overlay = audit(bits, transfer=args.transfer)
        if args.csv:
            writer.writerows(overlay)
        else:
            print(bits, dict(counts), "new", dict(Counter(r[5] for r in overlay)))


if __name__ == "__main__":
    main()
