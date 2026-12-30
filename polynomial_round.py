"""Replay the 35–37-bit update for reports 485 through 488."""
import argparse
import csv
from pathlib import Path

import blc
from blocks_bound import named
import candidates35
from candidates35_grammar import grammar
from partial37 import variants
import ranges
import reject33
from screen37 import simplify
import spine_tail
import trapped35
import witness37
import word_budget33

ROOT = Path(__file__).parent / "results"
OLD, NEW = ROOT / "round482", ROOT / "round488"
FIELDS = "depth width prefix suffix budget".split()


def read(path):
    with path.open() as f:
        return list(csv.DictReader(f))


def write(path, rows):
    with path.open("w", newline="") as out:
        w = csv.DictWriter(out, list(rows[0]), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def spine_rows(rows, discover=False):
    if discover:
        for r in rows:
            hit = spine_tail.search(blc.parse(r["program"]))
            if hit is not None:
                config, count = hit
                yield ({k: r[k] for k in ("bits", "rank", "program")} |
                       dict(zip(FIELDS, map(str, config)), states=str(count)))
        return
    by_program = {r["program"]: r for r in rows}
    for saved in read(NEW / "spines.csv"):
        bits = saved["program"]
        r = by_program.pop(bits)
        assert all(r[k] == saved[k] for k in ("bits", "rank"))
        config = tuple(int(saved[k]) for k in FIELDS)
        assert config in spine_tail.POLICIES
        steps = spine_tail.trace(blc.parse(bits), *config)
        assert steps == int(saved["states"])
        yield saved


def replay(discover=False):
    rows = read(OLD / "open.csv")
    total = read(OLD / "total.csv")
    old = rows + [r for r in total if r["bound"] == "wide"]
    spines = list(spine_rows(rows, discover))
    certs = {r["program"] for r in spines}
    assert len(certs) == len(spines)
    changes, found = [], set()
    for r in old:
        size, rank, b = int(r["bits"]), int(r["rank"]), r["program"]
        assert b == ranges.program(size, rank)
        t = blc.parse(b)
        reasons = []
        if size == 35 and rank in candidates35.SOURCES:
            assert t == named(candidates35.SOURCES[rank])
            reasons.append("485")
            found.add(rank)
        if grammar(t):
            reasons.append("485b")
        if b in certs:
            reasons.append("487")
        if trapped35.trapped(t):
            assert size == 35 and rank == trapped35.RANK and t == trapped35.SOURCE
            reasons.append("488")
        if r["bound"] == "wide":
            for j, v in enumerate(variants(t, simplify(t))):
                if word_budget33.prove(v, maps=False, pack=True) == "marked":
                    reasons.append(f"488b.{j}")
                    break
        if reasons:
            changes.append({k: r[k] for k in ("bits", "rank", "program", "term", "bound")}
                           | dict(new_bound="below_L", reports=" ".join(reasons)))
    assert found == set(candidates35.SOURCES)
    done = {r["program"] for r in changes}
    assert len(done) == len(changes)
    remaining = [r for r in rows if r["program"] not in done]
    potential = [r for r in total if r["program"] not in done]
    # The 35-bit lower bound needs a genuine failure of full normalization
    # for every remaining unrestricted rival. Replay each individual proof.
    for r in remaining:
        if r["bits"] == "35":
            b, proof = r["program"], r["exclusion"]
            if proof.startswith(("late-", "large-", "pump-200")):
                assert witness37.replay(b, proof), r
            else:
                point, method = reject33.witness33(blc.parse(b))
                assert proof == f"{method}@{point}", r
    assert all(r["bits"] != "35" for r in potential)
    assert all(r["exclusion"] for r in remaining if r["bits"] == "35")
    summary = []
    for prior in read(OLD / "summary.csv"):
        size = prior["bits"]
        now = {k: int(v) for k, v in prior.items()}
        for r in changes:
            if r["bits"] == size:
                now["below_L"] += 1
                now["open" if r["bound"] == "?" else "wide"] -= 1
        now["open_without_witness"] = sum(r["bits"] == size and not r["exclusion"]
                                           for r in remaining)
        now["total_vs_B"] = sum(r["bits"] == size for r in potential)
        assert now["open"] == sum(r["bits"] == size for r in remaining)
        assert now["total"] == sum(now[k] for k in ("open", "wide", "resets", "below_L"))
        summary.append({k: str(v) for k, v in now.items()})
    return dict(spines=spines, changes=changes, open=remaining, total=potential, summary=summary)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--discover", action="store_true", help="repeat search on all 1,288 cases")
    p.add_argument("--write", action="store_true", help="write the updated ledgers")
    args = p.parse_args()
    tables = replay(args.discover)
    for name, rows in tables.items():
        path = NEW / f"{name}.csv"
        if args.write:
            write(path, rows)
        else:
            assert rows == read(path), name
        print(name, len(rows))
    for r in tables["summary"]:
        print(r)
