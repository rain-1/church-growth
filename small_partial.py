"""Numerical tail exclusion by lazy control flow. Note 284."""
from collections import defaultdict, Counter
import csv
from pathlib import Path

import atlas
import dag38
from partial29 import DATA, dag_rule, display, simplify, symbolic_mask
from partial_masks import dag_mask
from partial_probe import wrong_word, superpower
import positive
import word_bound

import blc
from tail_flow import tail_input

LETTER = -1
WORD = -2


def no_word(term, k=1, mode=0, minimum=2, limit=5000):
    """Check that applying to two fresh names can never return a unary word."""
    code = []
    def build(t):
        i = len(code)
        code.append(None)
        if t is None:
            seed = build(0)
            step = build(1)
            call = len(code)
            code.append((step, i))
            code[i] = (seed, call, 'choice')
        elif isinstance(t, str):
            code[i] = t
        else:
            code[i] = t if type(t) is int else tuple(map(build, t))
        return i

    if k < 0 or mode not in range(4) or minimum < 0:
        raise ValueError("invalid flow parameters")
    # Sites 0 and 1 supply the final two operands. Each must see a lambda.
    i = build((((term, tail_input(minimum)), "f"), "x"))
    root = (i, (), ())
    values, edges, callers = defaultdict(set), defaultdict(set), defaultdict(set)
    pending = [(root, None)]
    active = set()

    def transfer(site, v):
        i,e,c = site
        a = code[i][1]
        arg = a,e,c
        if type(v) is int:
            if i > 1 and v == LETTER:
                link(arg, site, True)
            return
        f,s = v
        d = ((i,) + c)[:k]
        x = f,d
        if mode and type(code[a]) is int:
            x = e[code[a]]
        elif mode == 2:
            x = f, ((i,) + (s[0][1] if s else ()))[:k]
        elif mode == 3:
            x = f, ((i,) + tuple(b[1][0] if b[1] else -1 for b in s+e) + c)[:k]
        link(arg,x)
        link((code[f][0], (x,) + s, d),site)

    def link(src, dst, word=False):
        if (dst,word) in edges[src]:
            return
        edges[src].add((dst,word))
        pending.extend((dst,v) for v in values[src] if not word or v == WORD)
        if len(src) == 3:
            pending.append((src,None))

    for _ in range(limit):
        if not pending:
            return True
        site, v = pending.pop()
        if v is not None:
            if v in values[site]:
                continue
            if site == root and v == WORD:
                return False
            values[site].add(v)
            pending.extend((d,v) for d,w in edges[site] if not w or v == WORD)
            for caller in callers[site]:
                transfer(caller,v)
            continue
        if site in active:
            continue
        active.add(site)
        i,e,c = site
        t = code[i]
        if type(t) is int:
            link(e[t],site)
        elif t in ('f','x'):
            pending.append((site,LETTER if t=='f' else WORD))
        elif len(t)==1:
            pending.append((site,(i,e)))
        elif len(t)==3:
            for arm in t[:2]:
                link((arm,e,c),site)
        else:
            fn=t[0],e,c
            callers[fn].add(site)
            pending.append((fn,None))
            for val in values[fn]:
                transfer(site,val)
    return False


# Case numbers are stable pilot identifiers, not ranks. Match entire sources.
SPECIAL = {
    '(λm.m(λa.am)(λa.a(λbc.b)))': 5,
    '(λm.m(λa.a(λbc.bm))m)': 12,
    '(λm.m(λa.a(λbc.mb))m)': 13,
    '(λm.mm)(λma.a(ma)m)': 18,
    '(λm.mm)(λma.m(aa)m)': 19,
    '(λm.m(mm))(λma.mam)': 20,
    '(λm.(λa.aa)(m(m(λa.a(λb.a)))))': 27,
    '(λm.m(λa.m)((λa.aa)(λa.aa)))': 28,
    '(λm.m(λab.ba)m(λa.aa))': 35,
    '(λm.m(λa.a(λb.a(λcd.b)))m)': 51,
    '(λm.m(λa.aa(λb.b(λc.b)))m)': 53,
    '(λm.(λa.aa)(m(λa.a(λb.a)))m)': 55,
    '(λm.mm)(λma.ma(mm))': 58,
    '(λm.mm)(λma.mamm)': 59,
    '(λm.(λa.aa)(λa.a(a(λb.m)a)))': 77,
    '(λm.(λa.aa)(λa.am(λb.ba)))': 78,
    '(λm.(λa.aa)(λa.am(a(λb.a))))': 79,
    '(λm.(λa.aa)(m(λa.m(a(λb.a)))))': 84,
    '(λm.(λa.aa)(m(λa.am(λb.a))))': 85,
    '(λm.(λa.aa)(m(λa.ma(λb.a))))': 86,
    '(λm.(λa.a(aa))(λa.m(a(λb.a))))': 90,
    '(λm.(λa.aaa)(λa.m(a(λb.a))))': 92,
    '(λm.m(λa.aa)(λabc.mb))': 96,
    '(λm.m(λa.aa)(λa.m(a(λb.a))))': 104,
    '(λm.(λa.aam)(m(λa.a(λb.a))))': 108,
    '(λm.m(λa.am)(λab.b(λcd.c)))': 110,
    '(λm.m(λa.am)(m(λab.ba)))': 111,
    '(λm.(λa.aa(λb.a))(λa.ama))': 112,
    '(λm.m(λa.a(ma))(λa.a(λb.a)))': 119,
    '(λm.m(λa.m(aa))(λa.a(λb.a)))': 120,
    '(λm.m(m(λa.am))(m(λab.a)))': 122,
    '(λm.m(λa.a(λbc.b(λd.d)))(λa.m))': 126,
    '(λm.m(λa.a(λbc.ab))(λa.m))': 127,
    '(λm.m(λa.a(λb.a(bb)))(λa.m))': 129,
    '(λm.m(λa.a(λb.bab))(λa.m))': 130,
    '(λm.m(λab.b(ba))m(λa.m))': 134,
    '(λm.m(λab.b(ab))m(λa.m))': 135,
    '(λm.m(λab.a(bb))m(λa.m))': 136,
    '(λm.m(λab.abb)m(λa.m))': 137,
    '(λm.m(λab.aa(bb))(λa.a))': 139,
    '(λm.m(λa.a(λbc.bm))(λa.a))': 140,
    '(λm.m(λa.a(λbc.mb))(λa.a))': 141,
    '(λm.m(λab.aa(λcd.b))m)': 148,
    '(λm.m(λa.a(λbc.a(λd.b)))m)': 154,
    '(λm.m(λa.a(λb.a(b(λc.b))))m)': 160,
    '(λm.m(λa.a(λb.ba(λc.b)))m)': 162,
    '(λm.m(λa.a(λb.ab(λc.b)))m)': 163,
    '(λm.m(λa.a(m(λb.b(λc.b))))m)': 164,
    '(λm.m(λa.am(λbc.cb))m)': 166,
    '(λm.m(m(λa.a(λb.a(λc.b))))m)': 168,
    '(λm.m(m(λa.am(λbc.b)))m)': 171,
    '(λm.(λa.a(ma))(λa.a(λb.a))m)': 173,
}
TOTAL = {20, 59, 78, 111, 166}
METHODS = ((0,0,2), (1,0,2), (2,1,2), (3,1,2), (3,2,2), (3,3,2), (1,1,5), (2,2,7))
EXTRA = ((2,0,3), (3,1,3), (4,1,4))


def decide(f):
    """Sufficient conclusions for 30–32. 'bounded' includes no numerical tail."""
    if len(blc.encode(f)) > 32:
        return
    g = simplify(f)
    if set(symbolic_mask(g)) == {"0"}:
        return "bounded", "no-mask"
    for t in (g, f):
        proof = positive.search(t, policies=DATA)
        if proof:
            return "bounded", "data-" + proof["policy"]
    if dag_rule(g):
        return "bounded", "dag"
    if wrong_word(g) or superpower(g):
        return "bounded", "probe"
    for mode in range(7):
        for cap, mod in ((6, 2), (12, 12)):
            if dag_mask(g, cap, mod, mode) == "0":
                return "bounded", f"empty-{cap}-{mode}"
    for t in (g, f):
        if positive.search(t) and type(atlas.point(t, 0)) is int:
            return "total", "positive"
        if word_bound.prove(t) and all(type(atlas.point(t, n)) is int for n in (0, 1)):
            return "total", "words"
    for k, m, n in METHODS:
        if no_word(f, k, m, n):
            return "bounded", f"lazy-{k}-{m}-{n}"
    for t in (f, g):
        if all(dag38.classify(t, n, 6, 2, 2000, 8) == "div" for n in (6, 7)):
            return "bounded", "hungry"
    j = SPECIAL.get(display(f))
    if j is not None:
        if j in TOTAL:
            if all(type(atlas.point(f, i, 20000)) is int for i in (0, 1)):
                return "total", f"case-{j}"
            return
        return "bounded", f"case-{j}"
    for t in (f, g):
        for k, m, n in EXTRA:
            if no_word(t, k, m, n, 30000):
                return "bounded", f"large-{k}-{m}-{n}"


def audit():
    sources = {}
    with open("results/32/domains.csv") as inp:
        for r in csv.DictReader(inp):
            if r["domain"] == "cofinite":
                sources[r["program"]] = "cofinite"
    with open("results/32/frontier.csv") as inp:
        for r in csv.DictReader(inp):
            sources[r["program"]] = "open"
    if Counter(sources.values()) != {"cofinite": 12, "open": 685}:
        raise ValueError("incomplete domain supplement")
    rows = []
    for bits, domain in sources.items():
        t = blc.parse(bits)
        status, rule = decide(t) or ("unknown", "unknown")
        rows.append((bits, domain, status, rule, display(t)))
        if status == "unknown":
            print(bits, display(t))
    print(Counter((len(r[0]),r[2]) for r in rows))
    print(Counter(r[3].split("-")[0] for r in rows))
    if any(r[2] == "unknown" for r in rows):
        raise ValueError("comparison not covered")
    return rows


if __name__ == "__main__":
    rows = audit()
    target = Path("results/partial32.csv")
    with target.open("w") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(("program", "old_domain", "reason", "method", "term"))
        writer.writerows(rows)
