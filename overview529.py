"""Reconcile the archived populations cited in report 529, without rerunning proof search.

Run python3 -B overview529.py from the repository root. Read only the saved
ledgers. The strict-atlas comparison is by literal source, not a row number.
"""
import argparse
import csv
import gzip
import io
import sys
from collections import Counter
from pathlib import Path

import ranges
import residual495


def rows(name):
    with (Path("results") / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))


def programs(records):
    answer = {r["program"] for r in records}
    assert len(answer) == len(records)
    return answer


def strict_status(bits, targets):
    """Look up a batch with a single pass through each relevant archive."""
    if bits == 38:
        keys = {b.encode() for b in targets}
        found = {}
        for part in (1, 2):
            with gzip.open(f"results/38/strict-{part}.csv.gz") as stream:
                assert next(stream).strip().startswith(b"program,always,")
                for line in stream:
                    if line[:38] in keys:
                        source, status, *_ = line.decode().split(",")
                        assert source not in found
                        found[source] = status
        assert set(found) == targets
        return found
    labels = {int(r["byte"]): r["always"] for r in rows(f"{bits}/labels")}
    prior = {r["program"]: r["strict"] for r in rows("ordinal40")}
    prior.update({r["program"]: r["status"] for r in rows("race41")})
    prior.update({r["program"]: r["strict"] for r in rows("strict41-finish")})
    found = {}
    with gzip.open(f"results/{bits}/strict.bin.gz") as stream:
        for rank, source in sorted((ranges.rank(b), b) for b in targets):
            stream.seek(rank)
            label = labels[stream.read(1)[0]]
            found[source] = prior[source] if label == "open" else label
    return found


def before_ranks(bits):
    """Iteration order is always the original, zero-based closed-source rank."""
    if bits <= 41:
        for r in rows(f"round521/after528-{bits}"):
            yield int(r["rank"])
    else:
        yield from residual495.ranks(bits)


def wider(bits):
    """Stream without expanding the whole packed ledger or re-enumerating BLC."""
    labels = {int(r["byte"]): r["always"] for r in rows(f"{bits}/labels")}
    overlay = {}
    for path in ("race41", "strict41-transfer", "strict42", "strict42-next",
                 "strict42-round3", "strict42-round4", "strict42-round5",
                 "record-race", "demand-race"):
        for r in rows(path):
            if int(r["bits"]) != bits or r.get("section", "frontier") != "frontier":
                continue
            k = int(r["rank"])
            assert ranges.program(bits, k) == r["program"]
            status = r.get("strict", r.get("status"))
            if k in overlay and overlay[k] in ("yes", "no"):
                assert status == overlay[k]
            overlay[k] = status
    assert set(overlay) == {int(r["rank"]) for r in rows(f"{bits}/frontier")}
    assert set(overlay.values()) <= {"yes", "no", "open"}
    assert Counter(overlay.values())["open"] == {42: 25, 43: 485, 44: 1169}[bits]
    total, = rows(f"{bits}/summary")
    assert len(overlay) == int(total["open"])
    for status, expected in zip(("yes", "no"), {
            42: (48_788_821, 403_785_622), 43: (89_014_048, 751_900_186),
            44: (165_096_759, 1_408_233_824)}[bits]):
        assert int(total[status]) + Counter(overlay.values())[status] == expected
    with gzip.open(f"results/{bits}/strict.bin.gz") as stream:
        start, block, previous = 0, b"", -1
        scale = ranges.size(bits)
        for rank in before_ranks(bits):
            assert previous < rank < scale
            previous = rank
            if rank >= start + len(block):
                stream.seek(rank)
                start = rank
                block = stream.read(1024 * 1024)
            status = labels[block[rank-start]]
            assert (status == "open") == (rank in overlay)
            yield rank, overlay.get(rank, status)


OUT = Path("results/overview529")


def exclusions():
    with gzip.open(OUT / "strict.csv.gz", "rt") as source:
        for row in csv.DictReader(source):
            yield int(row["bits"]), int(row["rank"])


def display(bits, limit):
    removed = {rank for size, rank in exclusions() if size == bits}
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["bits", "rank", "program"])
    for rank in before_ranks(bits):
        if rank not in removed:
            out.writerow([bits, rank, ranges.program(bits, rank)])
            if limit is not None:
                limit -= 1
                if limit == 0:
                    return


def check(save):
    laws = rows("records38/laws")
    pairs = rows("records38/incomparable")
    atlas = programs(rows("records38/frontier"))
    assert len(laws) == 7362 and len(atlas) == 616
    assert sum(int(r["through37"]) for r in laws) == 5_305_195
    assert sum(int(r["at38"]) for r in laws) + len(atlas) == 4_383_517
    cross = sum({"A", "B"} <= set(r["winners_mod_12"]) for r in pairs)
    print("Atlas laws, placed, crossing pairs, recurring ties:",
          len(laws), 9_688_712-len(atlas), cross, len(pairs)-cross)
    assert (cross, len(pairs)-cross) == (1871, 122)
    strict = 9_688_712
    for bits in (39, 40, 41):
        summary, = rows(f"{bits}/summary")
        cases = programs(rows(f"{bits}/frontier"))
        assert len(cases) == int(summary["open"])
        closed = strict_status(bits, cases)
        assert set(closed.values()) <= {"yes", "no"}
        strict += int(summary["yes"]) + Counter(closed.values())["yes"]
    print("Strict through 41:", strict, "of", sum(ranges.size(i) for i in range(42)))
    assert strict == 58_559_034
    pending = programs(rows("demand-pending"))
    assert pending == programs(rows("record-pending")) - {
        r["program"] for r in rows("demand-race") if r["strict"] == "no"}
    assert len(pending) == 8

    scan = rows("wild/summary")
    assert [int(r["bits"]) for r in scan] == list(range(38, 47))
    for r in scan:
        assert int(r["programs"]) == ranges.size(int(r["bits"]))
        assert int(r["programs"]) == sum(int(r[c]) for c in ("retained", "binder", "bounded", "miss"))
    for name in ("programs", "retained", "shorter", "unrouted", "high", "review"):
        print(name, sum(int(r[name]) for r in scan))
    review = programs(rows("wild/review"))
    assert len(review) == sum(int(r["review"]) for r in scan)
    assert not pending & review
    pool = {int(r["bits"]): r for r in rows("unrouted/summary")}
    assert {bits: r["programs"] for bits, r in pool.items()} == {
        int(r["bits"]): r["unrouted"] for r in scan}
    current = {bits: int(r["open"]) for bits, r in pool.items()}
    removed, counts = [], []
    active = Counter()
    exclusive = Counter()
    methods = ("capture", "force", "lazy", "survive", "square", "slot")
    extras = programs(rows("round521/proofs528"))
    for r in rows("round521/frontier"):
        bits = int(r["bits"])
        matrix = rows(f"round521/matrix{bits}")
        initial = programs(matrix)
        assert len(initial) == int(r["sources"])
        solved = set()
        for row in matrix:
            hits = [name for name in methods if row[name]]
            active.update(hits)
            if len(hits) == 1:
                exclusive.update(hits)
            if hits:
                solved.add(row["program"])
        assert len(solved) == int(r["first_six"]) and not (solved & extras)
        after = rows(f"round521/after528-{bits}")
        left = programs(after)
        assert left == initial - solved - extras and not (left & review)
        assert all(ranges.rank(x["program"]) == int(x["rank"]) for x in after)
        current[bits] = len(left)
        assert len(left) == int(r["remaining"])
        status = strict_status(bits, left | (atlas if bits == 38 else set()))
        if bits == 38:
            assert all(status[b] == "yes" for b in atlas)
            assert {ranges.rank(b) for b in left & atlas} == {32819659}
            print("38-bit atlas and unrouted overlap: rank 32819659")
        assert set(status.values()) <= {"yes", "no"}
        hits = sorted(ranges.rank(b) for b in left if status[b] == "yes")
        removed.extend((bits, rank) for rank in hits)
        counts.append((bits, len(left), len(hits), len(left)-len(hits), 0))
    print("Hits", dict(active), "exclusive", dict(exclusive))
    total = sum(int(r["programs"]) for r in pool.values())
    print("Unrouted original, excluded, left:", total, total-sum(current.values()), sum(current.values()))
    assert total == 65_055_964 and sum(current.values()) == 18_536_163
    for bits in (42, 43, 44):
        hist = Counter()
        for rank, status in wider(bits):
            hist[status] += 1
            if status == "yes":
                removed.append((bits, rank))
        assert hist.total() == current[bits]
        counts.append((bits, hist.total(), hist["yes"], hist["no"], hist["open"]))
    print("bits, before, strict yes, strict no, strict open")
    for row in counts:
        print(*row)
    print("Excluded by strictness:", len(removed), "left at 38–46:", sum(current.values())-len(removed))
    fields = ["bits", "before", "strict_yes", "strict_no", "strict_open", "remaining"]
    data = [(*r, r[3]+r[4]) for r in counts]
    assert len(removed) == 164_475 and sum(r[-1] for r in data[:4]) == 3823
    removed_set = set(removed)
    assert len(removed_set) == len(removed) and counts[0][2] == 1
    if save:
        OUT.mkdir(exist_ok=True)
        with (OUT / "summary.csv").open("w") as f:
            out = csv.writer(f, lineterminator="\n")
            out.writerow(fields)
            out.writerows(data)
        with (OUT / "strict.csv.gz").open("wb") as file:
            with gzip.GzipFile("", "wb", fileobj=file, mtime=0) as compressed:
                with io.TextIOWrapper(compressed) as f:
                    out = csv.writer(f, lineterminator="\n")
                    out.writerow(["bits", "rank"])
                    out.writerows(removed)
    assert list(exclusions()) == removed
    assert [tuple(int(r[k]) for k in fields) for r in rows("overview529/summary")] == data
    assert not any((42, ranges.rank(b)) in removed_set for b in pending)
    for bits in range(38, 42):
        kept = [r for r in rows(f"round521/after528-{bits}")
                if (bits, int(r["rank"])) not in removed_set]
        name = f"after529-{bits}"
        if save:
            with (OUT / (name + ".csv")).open("w") as f:
                out = csv.DictWriter(f, fieldnames=["rank", "program", "term"], lineterminator="\n")
                out.writeheader()
                out.writerows(kept)
        assert kept == rows("overview529/" + name)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--save", action="store_true", help="regenerate the ledgers and small lists")
    mode.add_argument("--remaining", type=int, choices=range(38, 47), help="print updated CSV")
    parser.add_argument("--limit", type=int, help="first N rows of --remaining")
    args = parser.parse_args()
    if args.limit is not None and (not args.remaining or args.limit < 1):
        parser.error("--limit requires --remaining and a positive number")
    if args.remaining:
        display(args.remaining, args.limit)
    else:
        check(args.save)
