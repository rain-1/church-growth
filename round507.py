"""Replay five independent exclusions on the frozen round 501 survivors."""
import argparse
import csv
import io
from multiprocessing import Pool
from pathlib import Path

import blc
import clear511
import orbit510
from partial29 import display
import peel508
import ranges
import residue509
import strip512

ROOT = Path(__file__).parent / "results"
BASE = ("rank", "program", "term")
RULES = dict(peel=peel508.prove, phase=residue509.prove,
             orbit=orbit510.prove, clear=clear511.prove, strip=strip512.prove)


def solve(job):
    n, row = job
    k, s, t = row
    b = blc.parse(s)
    if ranges.program(n, int(k)) != s or t != display(b):
        raise ValueError(f"source mismatch at {n}/{k}")
    hits = {key: rule(b) or "" for key, rule in RULES.items()}
    if hits["phase"] and not residue509.check(b, hits["phase"]):
        raise ValueError(f"unverified grammar at {n}/{k}")
    return tuple(hits.values())


def publish(name, fields, rows, write):
    path = ROOT / "round507" / (name + ".csv")
    buf = io.StringIO()
    out = csv.writer(buf, lineterminator="\n")
    out.writerow(fields)
    out.writerows(rows)
    data = buf.getvalue().encode()
    if write:
        path.parent.mkdir(exist_ok=True)
        path.write_bytes(data)
    elif data != path.read_bytes():
        raise ValueError(f"replay mismatch in {path}")


def run(jobs, write):
    summary = []
    with Pool(jobs) as pool:
        for n in range(38, 42):
            with (ROOT / "round501" / f"open{n}.csv").open() as f:
                reader = csv.reader(f)
                if tuple(next(reader)) != BASE:
                    raise ValueError("unexpected source format")
                sources = list(reader)
            if len({s for k, s, t in sources}) != len(sources):
                raise ValueError("duplicate source")
            proofs = list(pool.imap(solve, ((n, r) for r in sources), chunksize=16))
            matrix = [r + list(p) for r, p in zip(sources, proofs)]
            residual = [r for r, p in zip(sources, proofs) if not any(p)]
            hits = [sum(map(bool, col)) for col in zip(*proofs)]
            only = [sum(bool(p[i]) and sum(map(bool, p)) == 1 for p in proofs)
                    for i in range(len(RULES))]
            total = len(sources) - len(residual)
            summary.append([n, len(sources), *hits, *only, total - sum(only),
                            total, len(residual)])
            publish(f"matrix{n}", (*BASE, *RULES), matrix, write)
            publish(f"open{n}", BASE, residual, write)
            print(*summary[-1], flush=True)
    publish("summary", ("bits", "sources", *RULES, *("only_" + k for k in RULES),
                        "multiple", "union", "open"), summary, write)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=1)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    run(args.jobs, args.write)
