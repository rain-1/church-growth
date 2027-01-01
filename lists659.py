"""Verify the unique pointwise size champion at each budget 4–29. Notes 659–660."""
import csv
import gzip
from collections import Counter, defaultdict

import blc
import early656
import exchange653
import positive
import short658
import size652
from partial29 import display
from tier35 import simplify

WINNER = "0001011000011000011011010"
# Complete reducts numbered as in report 659, independent of generator order.
WORDS = (
    "(λma.m(λbc.c(b(λd.b))))",  # 1
    "(λma.m(λb.ba)mm)",  # 2
    "(λm.m(λab.b(a(λc.cb))))",  # 3
    "(λm.m(λab.b(a(λc.bc))))",  # 4
    "(λm.m(λab.a(m(ba))))",  # 5
    "(λm.m(λab.a(mba)))",  # 6
    "(λm.m(λab.m(b(aa))))",  # 7
    "(λm.m(λab.m(a(ba))))",  # 8
    "(λm.m(λab.m(aba)))",  # 9
    "(λm.m(λab.m(aab)))",  # 10
    "(λm.m(λab.ba(am)))",  # 11
    "(λm.m(λab.am(ba)))",  # 12
    "(λm.m(λab.b(am)a))",  # 13
    "(λm.m(λab.a(mb)a))",  # 14
    "(λm.m(λab.m(ab)a))",  # 15
    "(λm.m(λab.mbaa))",  # 16
    "(λm.m(λab.amba))",  # 17
    "(λm.m(λab.a(λc.cb)b))",  # 18
    "(λm.m(λab.a(λc.bc)b))",  # 19
    "(λm.m(λa.m(λb.b(am))))",  # 20
    "(λm.m(λa.m(λb.a(mb))))",  # 21
    "(λm.m(λa.m(λb.m(ba))))",  # 22
    "(λm.m(λa.m(λb.mba)))",  # 23
    "(λm.m(m(λa.aa)(λab.m)))",  # 24
    "(λm.m(m(λa.am)(λab.a)))",  # 25
    "(λm.m(m(λabc.a)mm))",  # 26
    "(λm.m(λa.am)(λa.m(λb.bm)))",  # 27
    "(λm.m(λa.am)(m(λab.a)))",  # 28
    "(λm.m(λa.a(λb.ba))(λa.m))",  # 29
    "(λm.m(λa.a(λb.ab))(λa.m))",  # 30
    "(λm.m(λab.ba)m(λa.m))",  # 31
    "(λm.m(λa.a(λb.bm))(λa.a))",  # 32
    "(λm.m(λab.ab(λc.b))m)",  # 33
    "(λm.m(λa.a(λbc.ca))m)",  # 34
    "(λm.m(λa.a(λb.a(λc.b)))m)",  # 35
    "(λm.m(λa.am(λbc.b))m)",  # 36
    "(λm.m(λa.a(λbc.b)m)m)",  # 37
    "(λm.m(λa.aa)(λab.m)m)",  # 38
    "(λm.m(λa.am)(λab.a)m)",  # 39
    "(λm.m(λab.ba)(λa.m)m)",  # 40
    "(λm.m(λab.b(λc.a))mm)",  # 41
    "(λm.m(λabc.a)mmm)",  # 42
)
SPECIAL = {term: f"word-{i}" for i, term in enumerate(WORDS, 1)}
EXTRA = {
    25: ("families", {"reverse", "wrapped-test", "tower"}),
    26: ("orbits", {"reset", "feed-K", "stabilize", "neutral-power", "constant-list"}),
    27: ("closure", {"affine-unroll", "append-power", "append-thread",
                     "constant-algebra", "constant-tower", "feed-K-final",
                     "neutral-powers", "peel-pair", "reverse-identity",
                     "reverse-seed", "substitute"}),
    28: ("closure", {"affine-unroll", "constant-algebra", "neutral-powers"}),
}


def classify(t):
    """Justification for losing to the archived leader at this length (25–28)."""
    length = len(blc.encode(t))
    if length not in EXTRA or positive.free(t):
        return None
    u = simplify(t)
    if level := short658.classify(u):
        return "core-" + level
    policy, rules = EXTRA[length]
    p = positive.attempt(u, policy, 3000)
    if p and p["rule"] in rules:
        if p["rule"] == "constant-list" and display(u) != "(λm.m(λa.a(λb.bm))m)":
            return None
        return policy + "-" + p["rule"]
    if length == 28:
        return SPECIAL.get(display(u))


def audit(save=False):
    """Independently join the exceptions to all source spellings, including ties."""
    with (size652.DATA / "laws.csv").open() as src:
        laws = {r["law"]: tuple(map(int, r["branch_ranks"].split()))
                for r in csv.DictReader(src)}
    seen, lengths, methods = set(), Counter(), Counter()
    members = defaultdict(list)
    winners, checks = [], []
    diagonals = set()
    with gzip.open(size652.DATA / "programs.csv.gz", "rt") as src:
        for r in csv.DictReader(src):
            b, law = r["program"], r["law"]
            n = len(b)
            if n > 29:
                break  # Completeness is checked below at every length.
            t = blc.parse(b)
            if n < 4 or b in seen or blc.encode(t) != b:
                raise ValueError(b)
            seen.add(b)
            lengths[n] += 1
            if r["domain"] == "finite" and not law:
                continue
            if r["domain"] != "total":
                raise ValueError(r)
            if law:
                members[law].append(b)
                continue
            if n <= 24:
                rule = early656.classify(t)
            elif n <= 28:
                rule = classify(t)
            else:
                ceiling, tag, _ = size652.classify(b)
                rule = ceiling if ceiling == "primitive" else None
                if ceiling == "diagonal":
                    diagonals.add(b)
                    rule = tag
            if not rule:
                raise ValueError((b, display(t)))
            methods[n, rule] += 1
            checks.append((b, rule))
    if diagonals != set(exchange653.ORDER):
        raise ValueError("diagonal mismatch")
    for n in range(4, 30):
        if lengths[n] != blc.count("bits", n):
            raise ValueError(n)
        if n == 29:
            b, law = exchange653.ORDER[-1], "I"
        else:
            pool = {k: laws[k] for k, group in members.items()
                    if any(len(x) <= n for x in group)}
            law = size652.lead(pool)
            if not law:
                raise ValueError(("crossing", n))
            b, = (x for x in members[law] if len(x) <= n)
            if 22 <= n <= 28 and law != ("6338" if n <= 24 else "6418" if n < 28 else "6429"):
                raise ValueError((n, law))
        winners.append((n, b, display(blc.parse(b)), law))
    if save:
        size652.write(size652.OUT, "champions", "budget,program,term,law", winners)
        size652.write(size652.OUT, "comparisons", "program,rule", checks)
    return winners, methods


if __name__ == "__main__":
    winners, counts = audit(save=True)
    for n, b, formula, tag in winners:
        if len(b) == n:
            print(n, b, formula, tag)
    print("Nonfinite sources outside archived laws")
    for n in range(23, 30):
        c = Counter()
        for (m, rule), k in counts.items():
            if m == n:
                c[rule.split("-")[0]] += k
        print(n, dict(sorted(c.items())))
