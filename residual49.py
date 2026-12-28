"""Report 396. Group residual 49-bit questions after the literal-two sweep."""
from collections import Counter
import csv
from pathlib import Path
import sys
from flip49 import FLIP
from linear49 import uses, zero
from literal49 import STRICT, MELO, Reductions, Cap, size
from tick_census import tick
from verify_61 import M, app, encode, parse, require, step

P47 = ((app(1, 1, 1),), tick(2))
DELTA = (app(1, 1),)
PAD = ((app(2, M, 2, 2),),)
POWER = ((app(2, (2, M), 2, 1),),)
BARE = (app(1, (1, M), 1),)
J = ((1, (1, M)),)


def expanded(f):
    def lift(x):
        if x == M:
            return x
        if isinstance(x, int):
            return x + 1
        require(len(x) == 2, "unexpected binder")
        return tuple(map(lift, x))
    return (((lift(f[0]), 1),),)


def special(t):
    x = (app(1, (1, M), 1, ((2,),)),)
    if t in ((DELTA, x), (x, x)):
        return "constant"
    if t in ((DELTA, POWER), (POWER, POWER)):
        return "power"
    for j in (STRICT[0], STRICT[2]):
        u = expanded(j)
        if t in ((DELTA, u), (u, u), (j, j)):
            return "strict"
    while len(t) == 1:
        t = t[0]
        if isinstance(t, int):
            return
    if t == app(BARE, BARE, (BARE,)):
        return "constant-loop"
    if t in ((PAD, PAD), app(PAD, PAD, PAD)):
        return "pad"



def affine(t):
    if isinstance(t, int):
        return True
    return (len(t) == 2 or uses(t[0], 1) <= 1) and all(map(affine, t))


def numeric(t):
    if t == (J, J):
        return 2**256
    if t == M:
        return 2
    if isinstance(t, tuple) and len(t) == 2:
        a, b = map(numeric, t)
        if a and b and a * b.bit_length() <= 128:
            return b**a
    return 0


def affine_tail(t):
    # Read a prefix underneath binders, preserving all de Bruijn levels.
    block_r, block_l = (((2, M),),), (((M, 2),),)
    machine = Reductions()
    try:
        for _ in range(25):
            if size(t) > 400:
                break
            if len(t) == 1:
                t = t[0]
                if isinstance(t, int):
                    break
                continue
            n = numeric(t[0])
            if n and (affine(t[1]) or t[1] in (block_r, block_l)):
                return n
            f, args = t, []
            while isinstance(f, tuple) and len(f) == 2:
                args.append(f[1])
                f = f[0]
            if isinstance(f, int):
                break
            t = app(machine.sub(f[0], args.pop()), *reversed(args))
            if isinstance(t, int):
                break
    except Cap:
        pass
    return 0


def verdict(s):
    import normal_size
    import call_table
    t = parse(s)
    if s == MELO:
        return "reference", 0
    if s == FLIP:
        return "flip", 0
    if t == (P47,):
        return "pad47", 0
    if n := affine_tail(t):
        return "iterate", n
    for u in reducts(t):
        if rule := special(u):
            return rule, 0
    x = zero(t)
    try:
        bits = normal_size.trees(x, limit=20000).bits
    except (normal_size.Limit, RecursionError):
        pass
    else:
        require(0 < bits < 2**60, "size")
        return "tree", bits
    p = call_table.search(x, False, 20000)
    if p and p["rule"] == "finite_calls":
        require(call_table.validate(x, p), "table")
        return "finite", p["work"]
    return "open", 0


def reducts(t):
    # Closed head chains and complete developments under arbitrary binders.
    for mode in ("head", "parallel", "shrink"):
        u = t
        for _ in range(40):
            if size(u) > 400:
                break
            yield u
            if mode == "head":
                if len(u) == 1:
                    break
                v = step(u)
            else:
                try:
                    v = Reductions().develop(u, mode == "shrink")
                except Cap:
                    break
            if u == v:
                break
            u = v


def group(items):
    parent = {s: s for s in items}

    def find(s):
        while parent[s] != s:
            s = parent[s]
        return s

    index = {}
    for s in items:
        for u in reducts(parse(s)):
            a, b = find(s), find(index.setdefault(u, s))
            parent[max(a, b)] = min(a, b)
    return {s: find(s) for s in items}


def main(lambweh):
    sys.path.insert(0, str(lambweh.resolve()))
    rows = Path(__file__).resolve().parent / "results/literal49.tsv"
    with rows.open() as f:
        words = [r["blc"] for r in csv.DictReader(f, delimiter="\t")]
    require(len(words) == len(set(words)) == 119, "frontier")
    out = {s: verdict(s) for s in words}
    reps = group(words)
    counts = Counter(k for k, n in out.values())
    unknown = {reps[s] for s in words if out[s][0] == "open"}
    known = {reps[s] for s in words if out[s][0] != "open"}
    require(counts == {"open": 63, "tree": 16, "iterate": 14, "finite": 14,
                       "pad": 4, "strict": 2, "constant-loop": 1, "pad47": 1,
                       "power": 1, "constant": 1, "flip": 1, "reference": 1},
            "results changed")
    require(len(unknown) == 58 and not unknown & known, "groups")
    require(Counter(n for k, n in out.values() if k == "iterate") ==
            {65536: 12, 2**256: 2}, "iteration counts")
    print(counts, "open groups", len(unknown), file=sys.stderr)
    print("blc", "status", "number", "representative", sep="\t")
    for s in words:
        print(s, *out[s], reps[s], sep="\t")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
