"""Report 413. Join the new questions with a pinned Lambweh and bound typed reducts."""
from collections import Counter, defaultdict
import csv
import gzip
from pathlib import Path
import sys

from check_feedback49 import read
from hits49 import A
from linear49 import zero
from verify_61 import closed, encode, parse, require, step


def report(*args):
    print(*args, file=sys.stderr)


def csv_rows(file):
    with (gzip.open(file, "rt") if file.suffix == ".gz" else file.open()) as src:
        return list(csv.DictReader(src))


def baseline(folder, db):
    import thin
    import eta_transfer

    # Repeat the published post-graph joins, keeping even the completed rows.
    rows = csv_rows(folder / "sweep/remaining49.csv.gz")
    t = folder / "thin"
    pending = thin.update(rows, eta_transfer.pool(t))
    evidence = []
    pending = eta_transfer.finish(pending, db, evidence, [])
    require([" ".join(map(str, e)) for e in evidence] ==
            (t / "eta49.txt").read_text().splitlines(), "eta")
    pairs = {(m, b): ("diverge", "pairs")
             for m, b, *_ in map(str.split, (t / "pairs.txt").read_text().splitlines())}
    pending = thin.update(pending, pairs)
    require(pending == csv_rows(t / "remaining49.csv"), "thin join")
    old = {r["input"]: r["full"] for r in rows}
    left = {r["input"] for r in csv_rows(folder / "swarm/remaining49.csv")
            if r["full"] == "unknown"}
    decisions = {}
    for name in ("swarm", "intersections", "ranks", "compressed", "parameterized",
                 "unbounded", "width", "halting"):
        for r in csv_rows(folder / name / "decisions.csv"):
            b, v = r["input"], r["verdict"]
            if r["mode"] == "full" or (r["mode"] == "head" and v == "diverge"):
                require(old.get(b, "unknown") in ("unknown", v), "conflict")
                require(decisions.setdefault(b, v) == v, "decisions")
                if b in old:
                    old[b] = v
        if name == "swarm":
            require({b for b, v in old.items() if v == "unknown"} == left, "swarm join")
    old.update(decisions)
    report("open full after swarm and after overlays", len(left),
           sum(v == "unknown" for v in old.values()))
    report("case A", old.get(A, "absent"))
    require({r["input"] for r in csv_rows(folder / "halting/remaining49.csv")
             if r["full"] == "unknown"} == {b for b, v in old.items() if v == "unknown"},
            "halting join")
    for stem in ("eager49", "wrapper49", "feedback49", "hits49"):
        c = Counter()
        for r in read(stem):
            b = r["blc"]
            verdict = r.get("full", "diverges")
            prior = old.get(b, "absent")
            c[prior, verdict] += 1
            if verdict != "open" and prior in ("halt", "diverge"):
                require((verdict == "diverges") == (prior == "diverge"), b)
        report(stem, c)
    return old


def typed(key):
    import beta_types
    from refine import bounded, simplify
    t = parse(key)
    for i in range(10):
        if not bounded(t):
            break
        try:
            proof = beta_types.search(zero(t))
        except (RecursionError, StopIteration):
            proof = None
        if proof:
            u = zero(t)
            for _ in range(proof["passes"]):
                u = simplify(u)
            require(bounded(u) and beta_types.typable(u), "type replay")
            return f"stlc-{i}-{proof['passes']}"
        if len(t) == 1:
            break
        t = step(t)


def compare(old, sources, results, dest):
    # Compare exactly the named files. No verdict is inferred from absence.
    evidence = defaultdict(dict)
    for name in ("eager49", "hits49", "probe49", "feedback49", "wrapper49"):
        for r in read(name):
            b = r["blc"]
            verdict = r.get("full", "diverges")
            if name == "probe49":
                verdict = {"open": "open", "shared": "below"}.get(r["method"], "diverges")
            if verdict != "open":
                evidence[b][name] = verdict
    for stem, b, k in sources:
        score = results[k][0]
        if score != "open":
            evidence[b]["bridge49"] = score
    rows = []
    for b, proofs in sorted(evidence.items()):
        require(len(set(proofs.values())) == 1, "contradictory proofs")
        v = next(iter(proofs.values()))
        prior = old.get(b)
        full = "diverge" if v == "diverges" else "halt"
        require(prior in (None, "unknown", full), "baseline conflict")
        if prior == "unknown":
            rows.append((b, full, ",".join(proofs)))
    report("distinct transfers", Counter(v for b, v, p in rows))
    report("transfer by ledger", Counter(p for b, v, p in rows))
    if dest is not None:
        with dest.open("w") as out:
            print("blc", "full", "ledgers", sep="\t", file=out)
            for row in rows:
                print(*row, sep="\t", file=out)


def large(b):
    import normal_size
    import return_bounds
    t = zero(parse(b))
    p = return_bounds.exact(return_bounds.hoist(t), limit=3000)
    if p:
        require(p["rule"] == "exact" and p["verdict"] == "halt", "hoisted calls")
        return f"hoist-{p['calls']}"
    try:
        bits = normal_size.trees(t, limit=250000).bits
    except (RecursionError, normal_size.Limit):
        return
    require(0 < bits < 2**30020, "tree bound")
    return f"dag-{bits}"


def solve(group, old, db):
    import eta_transfer
    import blc
    short = {}
    for k in group:
        if len(k) <= 44:
            short[k] = db.lookup(k)["full"]
    for k, members in group.items():
        candidates = sorted({k, *members}, key=lambda b: (len(b), b))
        prior = {short.get(b, old.get(b)) for b in candidates}
        require(not {"halt", "diverge"} <= prior, "inconsistent class")
        if "diverge" in prior:
            b = next(b for b in candidates if short.get(b, old.get(b)) == "diverge")
            yield k, "diverges", "short" if b in short else "sweep", b
        elif method := typed(k):
            yield k, "below", method, k
        elif "halt" in prior:
            b = next(b for b in candidates if short.get(b, old.get(b)) == "halt")
            method = large(k)
            require(method, "unbounded normalizer")
            yield k, "below", method, k
        else:
            shorter = blc.encode(eta_transfer.contract(blc.parse(k)))
            if len(shorter) <= 44 and shorter != k and db.lookup(shorter)["full"] == "diverge":
                yield k, "diverges", "eta", shorter
            else:
                yield k, "open", "-", "-"


def main(lamb, dest):
    sys.path.insert(0, str(lamb))
    from lookup import Index
    wrappers = {r["blc"]: r["reduct"] for r in read("wrapper49")}
    sources, groups = [], defaultdict(set)
    for stem in ("wrapper49", "feedback49"):
        for r in read(stem):
            if r["full"] == "open":
                b = r["blc"]
                k = wrappers.get(b, b)
                sources.append((stem, b, k))
                groups[k].add(b)
    with Index(church=None) as db:
        old = baseline(lamb / "results", db)
        results = {k: (v, m, source) for k, v, m, source in solve(groups, old, db)}
    compare(old, sources, results, dest)
    print("family", "blc", "reduct", "score", "method", "witness", sep="\t")
    for stem, b, k in sources:
        print(stem, b, k, *results[k], sep="\t")
    for name in ("wrapper49", "feedback49"):
        items = [(b, k) for s, b, k in sources if s == name]
        report(name, Counter(results[k][1].split("-")[0] for _, k in items))
        report("scores", Counter(results[k][0] for _, k in items))
        report("goals", Counter(results[k][0] for k in {k for b, k in items}))
        if name == "wrapper49":
            report("capture", Counter((not closed(parse(b)[1][0][1][1]), results[k][0])
                                      for b, k in items))
        else:
            report("remaining probes", [r["row"] for r in read("feedback49")
                   if r["full"] == "open" and results[wrappers.get(r["blc"], r["blc"])][0] == "open"])


if __name__ == "__main__":
    sys.setrecursionlimit(4000)
    require(len(sys.argv) in (2, 3), "path to Lambweh and optional transfers TSV")
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]) if len(sys.argv) == 3 else None)
