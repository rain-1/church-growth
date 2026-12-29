"""Report 427. The composition family and its Church-input version.

Run with a pinned Lambweh checkout as the first argument. No outputs are
written by this script. The infinite weak-head argument is in the report.
"""
from collections import Counter, defaultdict
from itertools import product
from math import comb
from pathlib import Path
import sys

from check_feedback49 import read
from relay49 import contract, power
from verify_61 import encode, parse, require

DELTA = ((1, 1),)


def operator(w):
    require(set(w) == {"a", "b"}, "expected both letters")
    t = 1
    for ch in reversed(w):
        t = (3 if ch == "a" else 2, t)
    return (((t,),),)


def launch(k, w):
    return DELTA, (power(1, k, operator(w)),)


def function(w):
    return ((DELTA, (((2, 1), operator(w)),)),)


def check(k, w):
    a, b = w.count("a"), w.count("b")
    t, f = launch(k, w), function(w)
    require(parse(encode(t)) == t and parse(encode(f)) == f, "scope")
    require(len(encode(t)) == 20+4*k+6*a+5*b, "source cost")
    require(len(encode(f)) == 31+6*a+5*b, "function cost")
    numeral = ((power(2, k, 1),),)
    # First apply the outer function. Then contract C_k x and the
    # resulting lambda on B under the launcher, without firing Delta.
    u = contract((f, numeral), ())
    u = contract(u, (1, 0, 0))
    u = contract(u, (1, 0))
    require(u == t, "Church input")
    return encode(t)


def family(limit):
    for length in range(2, (limit-24)//5+1):
        for letters in product("ab", repeat=length):
            if len(set(letters)) == 1:
                continue
            w = "".join(letters)
            base = 20+6*w.count("a")+5*w.count("b")
            for k in range(1, (limit-base)//4+1):
                yield k, w


def count(limit):
    return sum(comb(a+b, a)*max(0, (limit-20-6*a-5*b)//4)
               for a in range(1, limit//6+1) for b in range(1, limit//5+1))


def main(folder):
    sys.path.insert(0, str(folder))
    import blc
    import call_table
    old = {r["blc"]: r for r in read("wrapper49")}
    last = {r["blc"]: r for r in read("round49")}
    small, all_cases = Counter(), Counter()
    groups = defaultdict(lambda: {"edge": [], "inside": []})
    check(0, "ab")
    seen = set()
    for k, w in family(61):
        bits = check(k, w)
        require(bits not in seen, "duplicate")
        seen.add(bits)
        t = blc.parse(bits)
        p = call_table.search(t, False, 20000)
        if p:
            require(call_table.validate(t, p), "replay")
        name = p["rule"] if p else "unknown"
        all_cases[name] += 1
        if len(bits) <= 49:
            small[name] += 1
        a, b = w.count("a"), w.count("b")
        if min(a, b) == 1 and max(a, b) >= 2:
            pos = "edge" if w[0] != w[-1] else "inside"
            groups[k, a, b][pos].append(name == "finite_calls")
        if len(bits) == 49:
            row = last[bits] if bits in last else old[bits]
            print(k, w, bits, row.get("row", "-"), row["full"], name,
                  p["work"] if p else "-")
    require(len(seen) == count(61), "census")
    for n in (49, 50, 51, 61, 70, 87, 100):
        print(n, count(n)-count(n-1), count(n))
    print("through 61", all_cases)
    print("through 49", small)
    for pos in ("edge", "inside"):
        flags = [ok for g in groups.values() for ok in g[pos]]
        print(pos, sum(flags), "of", len(flags))
    paired = Counter()
    for (k, a, b), g in groups.items():
        lhs, rhs = g["edge"], g["inside"]
        require(len(lhs) == 2 and len(rhs) == a+b-2, "incomplete group")
        diff = sum(rhs)*len(lhs) - sum(lhs)*len(rhs)
        paired["inside" if diff > 0 else "edge" if diff < 0 else "tie"] += 1
        if diff:
            print((k, a, b), "edge", sum(lhs), len(lhs), "inside", sum(rhs), len(rhs))
    print("matched groups", paired)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
