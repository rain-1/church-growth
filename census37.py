"""Assemble the five old profiles and the 35–37 bit running-record frontier."""
import argparse
from collections import Counter
import csv
import gzip
from multiprocessing import Pool
from pathlib import Path

import actions37
import blc
import coupled37
import odd37
import period37
import probes37
import ranges
import reset37
import witness37
from partial29 import display
from screen37 import OUT, stored


def read(name, folder=OUT):
    with stored(folder / (name + ".csv")) as src:
        return list(csv.DictReader(src))


def save(name, rows):
    with (OUT / (name + ".csv")).open("w", newline="") as out:
        fields = list(rows[0]) if rows else ["rank", "program", "term"]
        w = csv.DictWriter(out, fieldnames=fields, lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def prior():
    old = Path("results/partial34")
    rows = [r for name in ("prior", "rivals") for r in read(name, old) if r["record"] == "open"]
    if len({r["program"] for r in rows}) != 5 or len(rows) != 5:
        raise ValueError("unexpected previous frontier")
    result = []
    for r in rows:
        b = r["program"]
        f = blc.parse(b)
        if b == coupled37.BITS and coupled37.prove(f):
            method, hits, score, note = "coupled", "0", 0, 305
        elif b in (period37.THREAD, period37.DOUBLE) and period37.bound(f):
            method = period37.bound(f)
            u = [period37.output(b == period37.THREAD, i) for i in range(10)]
            hits = " ".join(str(i) for i, x in enumerate(u) if type(x) is int)
            score, note = max(x for x in u if type(x) is int), 304
        elif (method := odd37.reject(f)) in ("square", "append"):
            # Boundary cases of this report concern the two exact sources only.
            expected = {"square": "000101100001101000000101101110110",
                        "append": "0001011000011000000101101111011010"}
            if b != expected[method]:
                raise ValueError(b)
            hits, score = ("", -1) if method == "square" else ("0", 0)
            note = 303
        else:
            raise ValueError(b)
        result.append(dict(bits=len(b), rank=ranges.rank(b), program=b, term=display(f),
                           method=method, hits=hits, record=score, report=note))
    return result


MODELS = list(actions37.models())
LEADERS = {getattr(reset37, name): name.lower()
           for name in ("SEED", "SQUARE", "CLOCK", "DELAY", "OUTER", "PROBE")}


def finish(r):
    b = r["program"]
    f = blc.parse(b)
    action = actions37.prove(f, MODELS) or ""
    probe = probes37.search(b) or ""
    bound = r["bound"]
    exclusion = r["exclusion"]
    if action or probe not in ("", "resource"):
        bound = "low"
    if b in LEADERS:
        if bound != "?" or reset37.decode(f) is None:
            raise ValueError(("conflicting proof", b, action, probe))
        bound = LEADERS[b]
        exclusion = "reset@5"
    if bound in ("?", "wide") and not exclusion:
        exclusion = witness37.saved().get(b, "")
    against_d = ("<"*6 if bound in ("low", "wide") else reset37.signs(b, reset37.D))
    against_c = ("<"*6 if bound in ("low", "wide") else reset37.signs(b, reset37.CLOCK))
    return dict(bits=len(b), rank=r["rank"], program=b, term=r["term"], action=action,
                probe=probe, bound=bound, exclusion=exclusion, vs_D=against_d, vs_clock=against_c)


def verify(n):
    stats = {r["method"]: int(r["count"]) for r in read(f"counts{n}")}
    if sum(stats.values()) != blc.count("bits", n):
        raise ValueError(n)
    rows = read(f"screen{n}")
    if len(rows) != stats["open"]:
        raise ValueError(n)
    previous = -1
    for r in rows:
        b, k = r["program"], int(r["rank"])
        if k <= previous or len(b) != n or ranges.rank(b) != k:
            raise ValueError(b)
        previous = k
    for stage in ("bounds", "rivals", "extra"):
        following = read(stage + str(n))
        for r, s in zip(rows, following, strict=True):
            if (r["rank"], r["program"]) != (s["rank"], s["program"]):
                raise ValueError((n, stage, r))
        rows = [r for r in following if r["bound"] != "low"]
    return rows


def next35(frontier):
    return [{k: r[k] for k in ("rank", "program", "term")} for r in frontier
            if int(r["bits"]) == 35 and r["bound"] == "?" and not r["exclusion"]]


def run(workers, pack=False):
    OUT.mkdir(exist_ok=True, parents=True)
    save("prior", prior())
    frontier = []
    summary = []
    with Pool(workers) as pool:
        for n in (35, 36, 37):
            rows = verify(n)
            batch = list(pool.imap(finish, rows, 2))
            frontier.extend(batch)
            c = Counter(r["bound"] for r in batch)
            total = blc.count("bits", n)
            action = sum(bool(r["action"]) for r in batch)
            probe = sum(r["probe"] not in ("", "resource") for r in batch)
            unresolved = [r for r in batch if r["bound"] == "?"]
            counts = dict(bits=n, total=total, extra=len(rows), action=action, probe=probe,
                          both=action+probe-c["low"], below_L=total-len(rows)+c["low"],
                          wide=c["wide"], resets=len(rows)-c["low"]-c["wide"]-c["?"],
                          open=len(unresolved), open_without_witness=sum(
                              not r["exclusion"] for r in unresolved),
                          total_vs_B=sum(r["bound"] in ("?", "wide") and not r["exclusion"]
                                         for r in batch))
            print(counts, flush=True)
            summary.append(counts)
            if pack:
                for stem in ("screen", "bounds"):
                    raw = OUT / f"{stem}{n}.csv"
                    if raw.exists():
                        raw.with_suffix(".csv.gz").write_bytes(gzip.compress(raw.read_bytes(), mtime=0))
    if {r["program"] for r in frontier if r["bound"] in LEADERS.values()} != set(LEADERS):
        raise ValueError("missing a reset")
    save("frontier", frontier)
    save("open", [r for r in frontier if r["bound"] == "?"])
    save("total", [r for r in frontier if r["bound"] in ("?", "wide") and not r["exclusion"]])
    save("summary", summary)
    save("next35", next35(frontier))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--pack", action="store_true")
    args = parser.parse_args()
    run(args.jobs, args.pack)
