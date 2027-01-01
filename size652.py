"""Pointwise unshared size census. See reports 652–655.

The frozen archive supplies domain proofs and exact eventual size laws.
Numeral-only exclusions and numerical ceilings are deliberately ignored.
"""
import csv
import gzip
from collections import Counter, defaultdict
from math import lcm
from pathlib import Path

import blc
import exchange653
import positive
import positive654
import words652
from partial29 import display
from tier35 import simplify

DATA = Path("results/order32")
OUT = Path("results/size652")
DIAGONALS = dict(zip(exchange653.ORDER, "QDHLPI", strict=True))

# Exact reducts covered by the short inductions in report 652, on n >= 3.
CASES = {
    "reset": ("λma.m(λbc.c(b(λd.b)))", "λma.m(λbcd.bdb)",
              "λm.m(λabc.m(aa))", "λm.m(λab.b(a(λc.a)))m"),
    "guarded-map": ("λm.m(λab.b(a(λc.cb)))", "λm.m(λab.a(λc.cb)b)",
                    "λm.m(λab.a(λc.c(bb)))"),
    "append": ("λm.m(λab.ab(λc.b))m", "λm.m(λab.ab(λc.a))m",
               "λm.m(λa.m(λb.a(λc.b)b))"),
    "layers": ("λm.m(m(λabc.a)mm)", "λm.m(λabc.a)mmm"),
    "reverse": ("λm.m(λab.ba)m(λa.m)", "λm.m(λa.a(λbc.ca))m",
                "λm.m(λab.ba)(λa.m)m", "λm.m(λab.b(λc.a))mm",
                "λm.m(m(λab.ba)mm)", "λm.m(λab.ba)m(λab.b)",
                "λm.m(λab.ba)(λab.b)m"),
    "lists": ("λm.m(λa.a(λb.ba))(λa.m)", "λm.m(m(λa.a(λb.ba))m)",
              "λm.m(λa.a(a(λb.ba)))m"),
}
SPECIAL = {"(" + u + ")": tag for tag, terms in CASES.items() for u in terms}


def classify(bits):
    t = blc.parse(bits)
    g = simplify(t)
    if bits in DIAGONALS:
        return "diagonal", DIAGONALS[bits], t
    best = None
    for v in dict.fromkeys((g, t)):
        p = positive.search(v, policies=positive654.ALL)
        if p:
            k = positive654.classify(v, p)
            if not k:
                raise ValueError((bits, p))
            proof = k, p["policy"] + "/" + p["rule"], v
            if k == "primitive":
                return proof
            best = proof
        tag = words652.prove(v)
        if tag is not None:
            return "primitive", f"guarded/{tag}", v
    special = SPECIAL.get(display(g))
    if special:
        return "primitive", "case/" + special, g
    return best or ("open", "unknown", g)


def lead(laws):
    """Require one law strictly above all others, separately in every phase."""
    top = max(laws, key=lambda a: min(laws[a]))
    x = laws[top]
    for key, y in laws.items():
        if key != top and any(x[i % len(x)] <= y[i % len(y)]
                              for i in range(lcm(len(x), len(y)))):
            return None
    return top


def write(folder, name, headers, data):
    with (folder / (name + ".csv")).open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(headers.split(","))
        writer.writerows(data)


def audit(last=32, folder=OUT):
    if not 4 <= last <= 32:
        raise ValueError(last)
    exchange653.check_sources()
    with (DATA / "laws.csv").open() as f:
        laws = {r["law"]: r for r in csv.DictReader(f)}
    seen = set()
    lengths, groups, members = Counter(), Counter(), Counter()
    shortest = defaultdict(list)
    detail, leaders = [], []
    with gzip.open(DATA / "programs.csv.gz", "rt") as src:
        for r in csv.DictReader(src):
            b, dom, law = r["program"], r["domain"], r["law"]
            n = len(b)
            if n > last:
                continue
            if (n < 4 or b in seen or blc.encode(blc.parse(b)) != b or
                    dom not in {"total", "finite", "cofinite", "open"}):
                raise ValueError(r)
            seen.add(b)
            lengths[n] += 1
            if law:
                if dom not in ("total", "cofinite") or law not in laws:
                    raise ValueError(r)
                members[law] += 1
                if n == len(laws[law]["shortest"]):
                    shortest[law].append(b)
                elif n < len(laws[law]["shortest"]):
                    raise ValueError(r)
                category = "size-law"
            elif dom == "finite":
                category = "excluded"
            else:
                category, method, t = classify(b)
                detail.append((b, dom, category, method, blc.encode(t), display(t)))
                if n <= 29 and category not in ("primitive", "diagonal"):
                    raise ValueError(detail[-1])
            groups[n, category] += 1
    if {b for b, _, c, *_ in detail if c == "diagonal"} != (
            set(DIAGONALS) if last >= 29 else set()):
        raise ValueError("unexpected diagonal census")
    for key, r in laws.items():
        if len(r["shortest"]) <= last and r["shortest"] not in shortest[key]:
            raise ValueError(key)
        if last == 32 and members[key] != int(r["members"]):
            raise ValueError(key)
    for n in range(4, last + 1):
        if lengths[n] != blc.count("bits", n):
            raise ValueError((n, lengths[n]))
        pool = {k: list(map(int, r["branch_ranks"].split())) for k, r in laws.items()
                if len(r["shortest"]) <= n}
        winner = lead(pool)
        if not winner:
            raise ValueError(("crossing at top", n))
        leaders.append((n, winner, laws[winner]["formulas"], " ".join(shortest[winner])))
    folder.mkdir(exist_ok=True, parents=True)
    titles = "bits,excluded,size-law,primitive,diagonal,omega-twice,open"
    rows = [(n, *(groups[n, c] for c in titles.split(",")[1:])) for n in range(4, last+1)]
    write(folder, "coverage", titles, rows)
    write(folder, "leaders", "budget,leading_archived_law,formula,shortest_programs", leaders)
    head = "program,archived_domain,ceiling,method,representative,term"
    write(folder, "exceptions", head, (r for r in detail if len(r[0]) <= 29))
    write(folder, "frontier", head, (r for r in detail if r[2] == "open"))
    write(folder, "methods", "bits,ceiling,method,count",
          ((*k, c) for k, c in sorted(Counter((len(r[0]), r[2], r[3]) for r in detail).items())))
    print("Verified", len(seen), "closed programs through", last, "bits")
    print(titles)
    for row in rows:
        if row[0] >= 22:
            print(*row)
    print("Total through 29", [sum(row[j] for row in rows if row[0] <= 29)
                               for j in range(1, len(rows[0]))])


if __name__ == "__main__":
    audit()
