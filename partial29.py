"""Audit arbitrary partial numerical records, using the frozen 32-bit census.

Run from the repository root. See notes 275–281 for the proof obligations.
The score ignores holes, even infinitely many. A failed proof is never a hole.
"""
import argparse
import csv
import gzip
from collections import Counter
from pathlib import Path

import blc
import dag38
import exchange29
import feedback_ladder
import indices
import numerals as nu
import positive
import rank
from scale import Unknown
from strata import N
from tier35 import simplify

LEDGER = Path("results/32/programs.csv.gz")
OUT = Path("results/partial29")
DATA = positive.POLICIES + ("orbit", "neutral", "wrapped", "linear")
FIRST_ORDER = {
    "closure": {"affine-unroll", "append-thread", "peel-pair",
                "reverse-seed", "feed-K-final", "neutral-powers"},
    "families": {"reverse", "tower"},
    "orbits": {"feed-K"},
    "words": {"projection-algebra"},
}


def records(last=29):
    if not 4 <= last <= 29:
        raise ValueError("the domain and law audit stops at 29 bits")
    seen = set()
    with gzip.open(LEDGER, "rt") as source:
        for row in csv.DictReader(source):
            bits = row["program"]
            if len(bits) > last:
                break
            if (bits in seen or blc.encode(blc.parse(bits)) != bits or
                    row["domain"] not in ("finite", "total")):
                raise ValueError(row)
            seen.add(bits)
            yield row
    if len(seen) != sum(blc.count("bits", i) for i in range(4, last+1)):
        raise ValueError("incomplete census")


def display(t, env=""):
    """Injective on small closed terms. All variable names are single letters."""
    if type(t) == int:
        return env[t]
    if len(t) == 1:
        names = ""
        while type(t) == tuple and len(t) == 1:
            alphabet = "mabcdefgijklopqrstuvwxyz"
            v = alphabet[len(env)] if len(env) < len(alphabet) else chr(0x4E00 + len(env))
            env = v + env
            names += v
            t = t[0]
        return "(λ" + names + "." + display(t, env) + ")"
    right = display(t[1], env)
    if type(t[1]) == tuple and len(t[1]) == 2:
        right = "(" + right + ")"
    return display(t[0], env) + right


# The finite exceptional clauses of note 276. Match the entire reduct.
SCHEMAS = {
    "composition": (
        "m(λa.m(λb.a(λc.b)))", "m(λab.ma(λc.b))",
        "m(λa.m(λb.a(λcd.b)))",
        "m(λab.ma(λcd.b))",
        "m(λa.m(λb.a(λc.cb)))", "m(λa.m(λb.a(λc.bc)))",
        "m(m(λa.m(λb.a(λc.b))))", "mm(λa.m(λb.a(λc.b)))",
        "m(λa.m(λb.a(mb)))", "m(λab.ma(mb))",
    ),
    "head": (
        "m(λab.a(mba))", "m(λab.m(ab)a)", "m(λa.m(λb.mba))",
        "m(λa.m(λb.a(λc.b)b))", "m(λab.ab(λc.b))m",
        "m(λab.ab(λc.a))m", "m(λab.ab(λcd.d))m",
    ),
    "reverse": (
        "m(λab.a(λc.cb))m", "m(λab.ba)m(λa.m)", "m(λa.a(λbc.ca))m",
        "m(λab.ba)(λa.m)m", "m(m(λab.ba)mm)", "m(λab.ba)(λab.b)m",
        "m(m(λab.ba))mm",
    ),
    "probe": ("m(m(λab.a(bb))m)",),
    "nested-list": ("m(λa.aa(λb.ba))m",),
}
SPECIAL = {"(λm." + body + ")": tag for tag, bodies in SCHEMAS.items()
           for body in bodies}
SPECIAL["(λma.m(λbc.cb)am)"] = "reverse"


def dag_rule(g):
    if all(dag38.classify(g, n, 6, 2, 1000, 0) != "?" for n in (6, 7)):
        return "dag-6-2-0"


def symbolic_mask(g):
    """Character i classifies the entire residue i, beyond input seven."""
    def bit(v):
        if v == nu.BAD:
            return "0"
        return "?" if v is None else "1"

    answer = bit(nu.classify((g, N)))
    if answer != "?":
        return answer
    try:
        rows = []
        for t in nu.tail(g, 8):
            c = bit(nu.classify(t, 8))
            rows.append("0" if c == "?" and nu.obstructed(t) else c)
        return "".join(rows)
    except (Unknown, RecursionError):
        return "?"


def bound(f):
    """Return comparison with H_0, method, and the term the method examined."""
    if len(blc.encode(f)) > 29:
        raise ValueError("the exceptional schemas have only been audited through 29 bits")
    if f == feedback_ladder.program(0, 0):
        return "equal", "feedback", f
    if f == blc.parse(exchange29.P):
        return "crosses", "exchange-P", f
    if f == blc.parse(exchange29.Q):
        return "below", "exchange-Q", f
    g = simplify(f)
    if set(symbolic_mask(g)) == {"0"}:
        return "below", "absent", g
    try:
        indices.extract(g)
        return "below", "arithmetic", g
    except (ValueError, Unknown, RecursionError):
        pass
    for t in dict.fromkeys((g, f)):
        proof = positive.search(t, policies=DATA)
        if proof:
            return "below", "data-" + proof["policy"], t
    rule = dag_rule(g)
    if rule:
        return "below", rule, g
    for t in dict.fromkeys((g, f)):
        for policy, rules in FIRST_ORDER.items():
            proof = positive.attempt(t, policy, 3000)
            if proof and proof["rule"] in rules:
                return "below", proof["rule"], t
    if rank.rule(g) in ("numeral-action", "rank"):
        return "below", rank.rule(g), g
    special = SPECIAL.get(display(g))
    if special:
        return "below", special, g
    return "open", "unknown", g


def leader_at(n):
    """Leader of the two from 24. Wins globally for sufficiently large n."""
    if n < 24:
        raise ValueError("the two-sided comparison starts at 24")
    return exchange29.P if exchange29.numerical(n)[0] else blc.encode(
        feedback_ladder.program(0, 0))


def audit():
    totals = Counter()
    detail = []
    for row in records():
        bits = row["program"]
        if row["domain"] == "finite":
            method = "finite"
        elif row["law"]:
            method = "size-law"
        elif row["always"] == "yes":
            method = "strict-index"
        else:
            outcome, method, t = bound(blc.parse(bits))
            detail.append((bits, outcome, method, blc.encode(t), display(t)))
        totals[len(bits), method] += 1
    OUT.mkdir(exist_ok=True)
    for name, headings, data in (
        ("bounds", "program,comparison,method,representative,term", detail),
        ("coverage", "bits,method,count",
         ((n, label, count) for (n, label), count in sorted(totals.items()))),
    ):
        with (OUT / (name + ".csv")).open("w") as out:
            w = csv.writer(out, lineterminator="\n")
            w.writerow(headings.split(","))
            w.writerows(data)
    print(sum(totals.values()), "programs,", len(detail), "additional bounds to check")
    print(Counter(row[1] for row in detail))
    for row in detail:
        if row[1] != "below":
            print(*row[:3], row[4])
    if any(row[1] == "open" for row in detail):
        raise ValueError("unresolved comparison in the census")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cutoff", type=int, help="compare H and P at N >= 24")
    args = parser.parse_args()
    if args.cutoff is None:
        audit()
    elif args.cutoff < 24:
        parser.error("comparison requires N >= 24")
    else:
        winner = leader_at(args.cutoff)
        print("Winner between H and P at", args.cutoff)
        print("P" if winner == exchange29.P else "H", winner)
