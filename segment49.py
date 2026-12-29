"""Directional composition proofs for report 429. Use positive de Bruijn indices."""
from functools import cache
from pathlib import Path
import sys

from composition_pilot import check, family
from verify_61 import require

B = "B"
N = "N"


class Cut(Exception):
    pass


def box(v, k=1):
    for _ in range(k):
        v = (v,)
    return v


def weight(v, cap=300000):
    s = 0
    stack = [v]
    while stack:
        u = stack.pop()
        s += len(u)
        if s > cap:
            raise Cut
        stack.extend(x for x in u if type(x) is tuple)
    return s


def apply(w, f, v):
    # No top-level N here. Nested N's are barriers, never erased.
    fuel = 3000000
    for a in reversed(f):
        if a == B:
            v = box(v)
        elif type(a) is tuple:
            if len(v)*w.count("b") + len(a)*w.count("a") > 300000:
                raise Cut
            fuel -= len(a) + len(v)
            if fuel < 0:
                raise Cut
            v = sum((a if c == "a" else v for c in w), ())
        else:
            raise ValueError("unsplit neutral")
    return v


def entrance(k, w):
    require(k >= 0 and set(w) == {"a", "b"}, "parameters")
    f = (B,)
    for _ in range(k):
        v = (B,)
        for _ in range(k):
            v = apply(w, f, v)
            weight(v)
        f = v
    return f


def pieces(v):
    start = 0
    for i, a in enumerate(v):
        if a == N:
            if start < i:
                yield v[start:i]
            start = i+1
    if start < len(v):
        yield v[start:]


def guarded(v, left):
    # At every depth, runs of B face a real N, not the end of the tuple.
    prev = None
    for a in (v if left else reversed(v)):
        if a == B and prev not in (N, B):
            return False
        if type(a) is tuple and not guarded(a, left):
            return False
        prev = a
    return True


def compress(w, f):
    # Summarize all N-delimited segments of a D-only scan, allowing
    # exponential repetition. Store the unfinished segment separately.
    left = w[0] == "b"
    require(w.count("a") == 1 and all(type(a) is tuple for a in f), "compression")
    out = set()
    live = ()
    fuel = 3000000
    for u in reversed(f):
        fuel -= len(live)+len(u)
        if fuel < 0 or len(live)+len(u) > 300000:
            raise Cut
        if w.count("b") > 1 and live:
            out.add(live)
        if left and w[-1] == "b":
            out.update(pieces(u))
            live = ()
            continue
        v = live + u if left else u + live
        if N not in v:
            live = v
        elif left:
            end = len(v)-1-v[::-1].index(N)
            out.update(pieces(v[:end]))
            live = v[end+1:]
        else:
            end = v.index(N)
            out.update(pieces(v[end+1:]))
            live = v[:end]
    if live:
        out.add(live)
    return out


def prove(k, w, trace=False):
    budget = 3000000
    stats = {"direct": 0, "split": 0, "guard": 0, "peak": 0}

    def split(v, depth):
        weight(v)
        return branches(set(pieces(v)), depth)

    def branches(children, depth):
        return max((work(s, depth) for s in sorted(children, key=repr)), default=0)

    @cache
    def work(s, depth):
        nonlocal budget
        n = weight(s)
        budget -= n
        if budget < 0 or depth > 80:
            raise Cut
        stats["peak"] = max(n, stats["peak"])
        if trace:
            print(depth, n, len(s), repr(s)[:90])
        if "aa" not in w:
            # Remove leading B's. Repeated copies of the unboxed word
            # are then separated by genuine neutral letters.
            r = 0
            while r < len(s) and s[r] == B:
                r += 1
            s = s[r:]
            if not s:
                return 1
        if (("aa" not in w and w.startswith("b") and all(type(a) is tuple and guarded(a, True) for a in s))
                or (w.endswith("b") and guarded(s+(N,), False))):
            stats["guard"] += 1
            return 1
        if w.count("a") == 1 and all(type(a) is tuple for a in s):
            stats["split"] += 1
            return 1+branches(compress(w, s), depth+1)
        stats["direct"] += 1
        return 1+split(apply(w, s, (N,)), depth+1)

    try:
        stats["depth"] = split(entrance(k, w), 0)
        return stats
    except (Cut, RecursionError):
        return None
    finally:
        work.cache_clear()


def pilot(folder):
    sys.path.insert(0, str(folder))
    import blc
    import call_table
    from collections import Counter
    stats = Counter()
    wins = []
    for k, w in family(61):
        bits = check(k, w)
        t = blc.parse(bits)
        p = call_table.search(t, False, 20000)
        if p:
            require(p["rule"] == "finite_calls" and call_table.validate(t, p), "finite proof")
        result = prove(k, w)
        stats[bool(p), bool(result)] += 1
        if result and not p:
            wins.append((len(bits), k, w))
    require(stats == {(False, False): 158, (False, True): 3,
                      (True, False): 13, (True, True): 157}, "comparison")
    require(sorted(wins) == [(49, 2, "bbba"), (51, 2, "aaab"), (57, 2, "aaaab")],
            "additional cases")
    print("finite calls, segments", sorted(stats.items()))
    print("additional", sorted(wins))

def replay():
    from itertools import product
    from check_feedback49 import read

    b, n, d = (B,), (N,), ((B,),)
    w = "bbba"
    require(entrance(2, w) == (b*3+d)*3+d, "launch")
    v1 = (n*3+b)*3+b
    v2 = box(v1, 3)*3+b
    v3 = box(v2, 3)*3+b
    require(apply(w, entrance(2, w), n) == box(v3, 3), "unboxed entrance")
    t = apply(w, v3, n)
    require(weight(t) == 717, "first price")
    children = set().union(*(compress(w, s) for s in compress(w, t)))
    require(children == {v2*i for i in range(1, 4)}, "cuts")
    for s, size in enumerate((249, 6945, 187737), 1):
        q = apply(w, v2*s, n)
        require(weight(q) == size and guarded(q, True), "protected child")
    require(not guarded(b+n, True) and not guarded(n+b, False), "direction")
    require(not guarded(box(b)+n, False) and not guarded(n+box(b), True),
            "same-level guard")
    for pattern in ("ba", "ab", "bbba", "abbb", "babb", "bbab"):
        for f in product((b, n, b+n, n+b, n+b+n, d), repeat=3):
            require(compress(pattern, f) == set(pieces(apply(pattern, f, n))),
                    "compressed segment mismatch")
    stats = prove(2, w)
    require(stats == dict(direct=5, split=4, guard=3, peak=187737, depth=6), "proof")
    rows = read("wrapper-open49")
    bits = check(2, w)
    require([r["row"] for r in rows if r["blc"] == bits] == ["13"], "ledger")
    require(len(rows) == 70 and len({r["row"] for r in rows}) == 70, "roster")
    print("wrapper 13", bits, stats, file=sys.stderr)
    return [r for r in rows if r["blc"] != bits]


if __name__ == "__main__":
    import csv
    rows = replay()
    if len(sys.argv) > 1:
        pilot(Path(sys.argv[1]).resolve())
    else:
        writer = csv.DictWriter(sys.stdout, fieldnames=list(rows[0]), delimiter="\t",
                                lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
