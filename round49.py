"""Report 426. Search or replay the 150 wrapper decisions on original syntax.

Usage: python3 -BO round49.py ../lambweh [--discover]
"""
import csv
import json
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path

from check_feedback49 import read
from eager49 import relevant
from price49 import BITS as PRICE, EXPECTED, count, dag_count
from verify_61 import encode, parse, require, step
import wall49

# Search hints for the four CTL questions from the later Lambweh experiment.
# Each requires the complete proof table and independent check on replay.
CTL = {31: (2, "head", 4, 1, 120000), 32: (0, "head", 4, 1, 100000),
       57: (0, "full", 6, 1, 200000), 62: (0, "full", 8, 0, 200000)}


def compile_blocks(t, separate):
    """Factor maximal open captures per block, or split at every lambda."""
    import stack_induction as st
    rules = {}

    def emit(t, env):
        if type(t) == int:
            return env[t]
        if len(t) == 2:
            return emit(t[0], env), emit(t[1], env)
        n = k = len(env)
        while type(t) == tuple and len(t) == 1:
            k += 1
            t = t[0]
            if separate:
                break
        b = emit(t, list(reversed(range(k))))
        captures = []

        def factor(x):
            if type(x) == int and (x < 0 or x >= n):
                return x
            if type(x) == int or (not separate and st.support(x)
                                   and not set(range(n, k)) & st.support(x)):
                if x not in captures:
                    captures.append(x)
                return k+captures.index(x)
            return factor(x[0]), factor(x[1])

        body = factor(b)
        names = [*range(k, k+len(captures)), *range(n, k)]
        compact = st.put(body, {x: i for i, x in enumerate(names)})
        require(st.put(compact, [*captures, *range(n, k)]) == b, "capture expansion")
        rule = len(names), compact
        return st.apply(rules.setdefault(rule, -len(rules)-1), *captures)

    root = emit(t, [])
    return root, {v: k for k, v in rules.items()}


def build(lamb, folder):
    # Raise only the cell limit. The binding and environment keys still fit in 16 bits.
    path = folder / "round.cc"
    code = (lamb/"sweep_flow.cc").read_text()
    require(code.count("16384") == 2, "unexpected flow version")
    path.write_text((lamb/"lazy_flow.cc").read_text().replace(
        '#include "sweep_flow.cc"', code.replace("16384", "65000")))
    exe = folder / "round"
    subprocess.run(["g++", "-std=c++17", "-O3", path, "-o", exe], check=True)
    return exe


def programs(t):
    import stack_induction as st
    import return_bounds as rb
    return {"lift": st.lift(t), "hoist": rb.hoist(t),
            "split": compile_blocks(t, True), "block": compile_blocks(t, False)}


def tables(b, recipe=None):
    import blc
    import return_bounds as rb
    import optional_returns as opt
    import stack_induction as st
    progs = programs(blc.parse(b))
    rel = relevant(parse(b))

    def schedule():
        for d in [1, 2, 3, 4, 5, 0]:
            for compiler in ("lift", "hoist"):
                for mode in ("head", "full"):
                    yield compiler, d, mode
        for compiler in progs:
            for d in range(7):
                if compiler in ("split", "block") or d == 6:
                    yield compiler, d, "full"
                if rel:
                    for m in ("strict", "eager"):
                        yield compiler, d, m

    for c, d, m in ([recipe] if recipe is not None else schedule()):
        p = progs[c]
        try:
            if m in ("head", "full"):
                hit = opt.analyze(p, d, m == "head", 12000)
            else:
                require(m in ("strict", "eager") and rel, "relevance")
                require(all(st.support(body) == set(range(n)) for n, body in p[1].values()),
                        "erasing compiler")
                hit = rb.analyze(p, d, 18000, m == "strict")
        except RecursionError:
            continue
        if hit:
            return ["returns", c, d, m, hit["tags"], hit["calls"], hit["empty"]]


def flows(b, exe, recipe=None):
    import lazy_flow
    import suspensions
    if recipe is None:
        plans = ((m, at, x, [3, 1, 11, 2, 12, 4, 5, 6, 23, 24, 25, 26, 13,
                              14, 15, 16, 33, 34, 35, 36, 32, 22, 31])
                 for m in ("head", "full")
                 for at, x in [("=", b), *suspensions.variants(b, m)])
    else:
        m, at, x, policy = recipe
        plans = [(m, at, x, [policy])]
    for m, at, x, policies in plans:
        if at == "=":
            require(x == b, "source")
        else:
            suspensions.check(b, x, at)
        result = lazy_flow.batch((exe, m, policies, 280000, [x]))
        if result:
            mode, key, policy, cells = result[0]
            require(key == x and m == mode, "flow key")
            return ["flow", m, at, x, policy, cells]


def solve(i, b, exe, saved=None):
    import blc
    import check_ctl
    import ctl
    import delay_rates
    import return_bounds as rb
    rule = None if saved is None else saved[0]
    t = parse(b)
    if rule in (None, "wall") and (p := wall49.proof(b)):
        require(p == (3, 2, 24, 24, 26, 24, 26) and wall49.checks(), "wall bound")
        return ["wall", *p]
    if rule in (None, "price") and b == PRICE:
        program = rb.hoist(blc.parse(b))
        size, calls, quotes = count(program)
        other, nodes = dag_count(program)
        require(size == other == EXPECTED < 2**30020, "price")
        return ["price", size, calls, quotes, nodes]
    if rule in (None, "rates") and (p := delay_rates.search(blc.parse(b))):
        return ["rates", p]
    if rule in (None, "ctl") and i in CTL:
        cut, m, depth, forward, cap = CTL[i]
        for _ in range(cut):
            t = step(t)
        x = blc.parse(encode(t))
        full = m == "full"
        p = ctl.search(x, full, 1, depth, cap, bool(forward))
        require(p and check_ctl.validate(x, full, p), "CTL")
        return ["ctl", m, cut, depth, forward, cap, len(p["states"])]
    if rule in (None, "returns"):
        if v := tables(b, saved[1:4] if saved else None):
            return v
    if rule in (None, "flow"):
        if v := flows(b, exe, saved[1:5] if saved else None):
            return v
    require(rule in (None, "open"), "unreplayed recipe")
    return ["open"]


def main(lamb, discover=False):
    sys.path.insert(0, str(lamb))
    import blc
    rows = [r["blc"] for r in read("open49") if r["family"] == "wrapper49"]
    require(len(rows) == len(set(rows)) == 150, "roster")
    with (lamb/"results/halting/remaining49.csv").open() as f:
        archive = {r["input"] for r in csv.DictReader(f) if r["full"] == "unknown"}
    saved = {} if discover else {r["blc"]: r for r in read("round49")}
    require(discover or saved.keys() == set(rows), "ledger keys")
    stats = Counter()
    cols = ("row", "blc", "full", "archive", "proof")
    print(*cols, sep="\t")
    with tempfile.TemporaryDirectory() as tmp:
        exe = build(lamb, Path(tmp))
        for i, b in enumerate(rows, 1):
            require(len(b) == 49 and b.startswith("01000110100001100110")
                    and blc.encode(blc.parse(b)) == b, "wrapper")
            p = solve(i, b, exe, None if discover else json.loads(saved[b]["proof"]))
            rule = p[0]
            status = ("open" if rule == "open" else "below" if rule in ("wall", "price")
                      else "diverges")
            row = (str(i), b, status, str(int(b in archive)),
                   json.dumps(p, separators=(",", ":"), sort_keys=True))
            if not discover:
                require(tuple(saved[b][k] for k in cols) == row, "ledger disagreement")
            stats[rule, b in archive] += 1
            print(*row, sep="\t", flush=True)
    print(stats, file=sys.stderr)


if __name__ == "__main__":
    sys.setrecursionlimit(5000)
    require(sys.argv[2:] in ([], ["--discover"]), "arguments")
    main(Path(sys.argv[1]).resolve(), bool(sys.argv[2:]))
