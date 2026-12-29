"""Report 451. Label-blind transfer tests from literal BLC.

The phase track recognizes the decomposition before invoking any rule.
The independent level track issues full-normalization certificates. A miss
has no negative meaning. No Lambweh checkout or third-party modules needed.
"""
from collections import Counter
import csv
from functools import cache
from itertools import product
import json
from pathlib import Path
import sys

from composition_pilot import DELTA, check, family, operator
from phase_search49 import certificate
from relay49 import lam, pair, power
from segment49 import B, N, Cut, apply, box, entrance, pieces, prove, weight
from semantic_blocks import head, identities, mixed
from verify_61 import app, parse, require

ROOT = Path(__file__).resolve().parent / "results"
UNITS = 30000
DEPTH = 4


def recognize(bits):
    """Recognize Delta (lambda x. x^k B_w), without row or status hints."""
    t = parse(bits)
    if not (pair(t) and t[0] == DELTA and lam(t[1])):
        return None
    k, t = 0, t[1][0]
    while pair(t) and t[0] == 1:
        k, t = k+1, t[1]
    for _ in range(3):
        if not lam(t):
            return None
        t = t[0]
    word = []
    while pair(t) and t[0] in (2, 3):
        word.append("a" if t[0] == 3 else "b")
        t = t[1]
    w = "".join(word)
    if not k or t != 1 or set(w) != {"a", "b"}:
        return None
    require(check(k, w) == bits, "re-encode")
    return k, w


def prefix(k, w):
    """Extract the actual comb at k=3 from scans, including its width."""
    if k != 3 or not w.startswith("b") or w.count("b") != 1:
        return None
    r = len(w)-1
    if r > 6:
        return None
    b, n = (B,), (N,)
    x = entrance(k, w)
    for _ in range(2):
        x = apply(w, x, n)
        require(x[:1] == n and N not in x[1:], "unique leading rigid")
        x = x[1:]
    # Linear-time scan for b a^r. Each D(t) appends t^r, each B wraps.
    z = list(n)
    for atom in reversed(x):
        if atom == B:
            z = [tuple(z)]
        else:
            require(isinstance(atom, tuple), "scan")
            z.extend(atom*r)
    z = tuple(z)
    if r <= 4:
        require(apply(w, x, n) == z, "direct scan")
    m = 0
    v = z
    while len(v) == 1 and isinstance(v[0], tuple):
        m += 1
        v = v[0]
    require(m == 3*r**3, "height")
    u = box(b)*(m//r)
    block = (b*(m+1)+(u+b)*(r-1)+u)*r
    v = n
    for _ in range(r):
        v = box(v+block, m)
    require(v == z, "nested prefix")
    # Inspect the innermost application B^(m+1)(U B)^(r-1) U N.
    a = apply(w, u, n)
    require(a == n+b*m, "C")
    for _ in range(r-1):
        a = apply(w, u+b, a)
    require(apply(w, block[-len(block)//r:], n) == box(a, m+1), "first comb")
    if r == 2:
        # Only here the complete comb is the one of reports 431 and 446.
        from remaining49 import block as two
        require(block == two(m), "two-copy P")
        identities(m, m, r)
        rule = certificate((m-2)//2)
        require(rule["word"] == "HHLO" + "HR"*((m-2)//2-2), "orbit schedule")
        return {"r": r, "height": m, "local": "orbit"}
    if r >= 4 and mixed(m, m):
        # M denotes the open D^(m-1)(g), f denotes F_j.
        op, f, M, h, z = operator(w), 1, 2, 3, 4
        require(head(app((op, f), (op, M), h, z))
                == (power(f, r, h), power(M, r, z)), "inner recurrence")
        return {"r": r, "height": m, "local": "inner-four"}
    return {"r": r, "height": m, "local": None}


def levels(v):
    """Solve for the starting level symbolically, with no level cutoff.

    A membership constraint is either free (None), impossible (-1), or
    one natural number. Every bare B must have the same box depth.
    """
    def meet(i, j):
        if i is None or i == j:
            return j
        return i if j is None else -1

    @cache
    def member(u):
        j = None
        for atom in u:
            if atom == B:
                j = meet(j, 0)
            elif atom != N:
                k = member(atom)
                if k is not None:
                    j = meet(j, k+1 if k >= 0 else -1)
        return j

    try:
        j = member(v)
        if j != -1:
            return ["member", j or 0]
        j, shift = None, 0
        for atom in reversed(v):
            if atom == B:
                shift += 1
            elif atom != N:
                k = member(atom)
                if k is not None:
                    if k < shift:
                        return None
                    j = meet(j, k-shift)
                    if j == -1:
                        return None
        return ["action", j or 0]
    finally:
        member.cache_clear()


def replay_levels(v, proof):
    """Independent, single-level derivation without the bitset search."""
    kind, j = proof
    require(type(j) is int and j >= 0, "level")

    def clean(u):
        return all(a == N or (isinstance(a, tuple) and clean(a)) for a in u)

    def member(u, i):
        if i == 0:
            return all(a in (N, B) or clean(a) for a in u)
        return all(a == N or (isinstance(a, tuple) and member(a, i-1)) for a in u)

    if kind == "member":
        require(member(v, j), "bad member")
    else:
        require(kind == "action", "proof kind")
        for a in reversed(v):
            if a == B:
                j += 1
            elif a != N:
                require(member(a, j), "bad action")


def solve(k, w):
    """Prove every child on every untyped scan. Nested lists are evidence."""
    fuel = 10*UNITS

    def visit(u, depth):
        nonlocal fuel
        fuel -= weight(u, UNITS)
        if fuel < 0:
            raise Cut
        hit = levels(u)
        if hit:
            return hit
        if depth == 0:
            raise Cut
        sc = apply(w, u, (N,))
        weight(sc, UNITS)
        return ["scan", [visit(v, depth-1) for v in dict.fromkeys(pieces(sc))]]

    if k > 4 or (k > 2 and len(w) > 5):
        return None
    try:
        return visit(entrance(k, w), DEPTH)
    except (Cut, RecursionError):
        return None


def replay(bits, proof):
    """Replay from literal BLC. The segment machine is shared with search."""
    source = recognize(bits)
    require(source is not None, "outside grammar")
    k, w = source

    def visit(u, item, depth):
        require(isinstance(item, list) and len(item) == 2, "proof shape")
        if item[0] != "scan":
            replay_levels(u, item)
            return
        require(depth and isinstance(item[1], list), "scan")
        children = list(dict.fromkeys(pieces(apply(w, u, (N,)))))
        require(len(children) == len(item[1]), "omitted demand")
        for child, evidence in zip(children, item[1]):
            visit(child, evidence, depth-1)

    visit(entrance(k, w), proof, DEPTH)


def classify(bits):
    source = recognize(bits)
    if source is None:
        return None, None, None
    k, w = source
    local = prefix(k, w)
    proof = solve(k, w)
    if proof:
        replay(bits, json.loads(json.dumps(proof)))
    return source, local, proof


def table(name, sep="\t"):
    with (ROOT/name).open(newline="") as stream:
        return list(csv.DictReader(stream, delimiter=sep))


def archive():
    # Report 429 exhaustively compared segments to finite calls here.
    hits = {check(2, w) for w in ("bbba", "aaab", "aaaab")}
    for name in ("semantic-calls.csv", "semantic-deep.csv"):
        hits.update(row["input"] for row in table(name, ",")
                    if row["panel"] == "composition"
                    and (row["first"] or row.get("calls") == "finite_calls"))
    return hits


def benchmark():
    old = table("round49.tsv")
    current = {row["blc"] for row in table("semantic-open49.tsv")}
    grid = {check(k, w) for k, w in family(61)}
    extra = {check(2, "".join(s)) for s in product("ab", repeat=7)
             if len(set(s)) == 2} | {check(3, "baaaaaa")}
    require(not grid & extra, "overlap")
    # Complete classification before consulting any outcomes.
    wrappers = {row["blc"]: row["row"] for row in old}
    tested = {bits: classify(bits) for bits in sorted(grid | extra | set(wrappers))}
    known = archive()
    require(known <= grid and current <= set(wrappers), "reference mismatch")
    for bits, (source, local, proof) in tested.items():
        panels = []
        if bits in wrappers:
            panels.append(("open49" if bits in current else "other49", wrappers[bits]))
        if bits in grid:
            panels.append(("grid", "covered" if bits in known else "outside"))
            if proof and bits not in known:
                require(prove(*source) is None, "segments also prove this")
        elif bits in extra:
            panels.append(("longer", ""))
        for panel, ref in panels:
            k, w = source or ("", "")
            yield dict(panel=panel, reference=ref, bits=len(bits), k=k, word=w,
                       height=local["height"] if local else "",
                       local=(local["local"] or "shape") if local else "",
                       proof=json.dumps(proof, separators=(",", ":")) if proof else "", blc=bits)


def main():
    rows = list(benchmark())
    writer = csv.DictWriter(sys.stdout, fieldnames=list(rows[0]), delimiter="\t",
                            lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    counts = Counter((r["panel"], bool(r["k"]), r["local"], bool(r["proof"])) for r in rows)
    for key, count in sorted(counts.items()):
        print(key, count, file=sys.stderr)
    print("beyond archive", [(r["k"], r["word"]) for r in rows
                            if r["reference"] == "outside" and r["proof"]], file=sys.stderr)


if __name__ == "__main__":
    main()
