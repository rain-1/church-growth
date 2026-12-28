"""Report 411. Exhaustive 49-bit search in Melo's wrapper, with capture."""
from collections import Counter, defaultdict
from pathlib import Path
import subprocess
import sys
import tempfile

import literal49
from flip49 import wrapper
from linear49 import arity, zero
from tick_census import Budget, contexts, normalize
from verify_61 import closed, encode, parse, require

ROOT = Path(__file__).resolve().parent


def report(*args):
    print(*args, file=sys.stderr, flush=True)


def build(src, exe):
    subprocess.run(["g++", "-std=c++17", "-O3", src, "-o", exe], check=True)


def front(tmp, lamb):
    gen, flow = tmp / "enum", tmp / "flow"
    build(ROOT / "wrapper49.cpp", gen)
    build(lamb / "lazy_flow.cc", flow)
    result = subprocess.run([gen], check=True, capture_output=True, text=True)
    report(result.stderr.rstrip())
    names, hard = {}, []
    for line in result.stdout.splitlines():
        bits, size = line.split()
        require(bits not in names and len(bits) == 49, "source")
        if int(size) < 0:
            hard.append(bits)
        else:
            require(0 < int(size) < 4096, "ordinary bound")
        names[bits] = int(size)
    pending = literal49.flow(flow, hard, 3000, (2, 3, 4))
    report(len(hard), "cutoffs,", len(pending), "after first flow")
    return names, pending


def simplify(t):
    try:
        return t[0], normalize(t[1], 2000)
    except (Budget, RecursionError):
        return t


def groups(pending):
    out = defaultdict(list)
    for bits in pending:
        t = simplify(parse(bits))
        require(closed(t), "normalization")
        out[encode(t)].append(bits)
    report(len(out), "groups")
    return out


def early(t):
    import normal_size
    import call_table
    x = zero(t)
    try:
        bits = normal_size.trees(x, limit=2500).bits
    except (RecursionError, normal_size.Limit):
        pass
    else:
        require(0 < bits < 2**30020, "tree bound")
        return "below", "shared"
    p = call_table.search(x, False, 3000)
    if p:
        require(call_table.validate(x, p), "call table")
        if p["rule"] == "finite_calls":
            return "below", "finite"
        require(p["rule"] == "cyclic_calls", "unexpected table")
        return "diverges", "cycle"


def late(t):
    import weight
    import nf_flow
    import normal_size
    import runtime49
    import orbit49
    from residual49 import reducts
    if literal49.size(t) <= 400:
        result = literal49.classify(t)
        if result == "pump":
            return "diverges", "pump"
        if result != "unknown" or runtime49.solve(t)[1] or orbit49.prove(t):
            return "below", "action"
    for j, u in enumerate(reducts(t)):
        if j >= 6:
            break
        if literal49.size(u) > 200:
            continue
        if len(encode(u)) <= 60 and weight.prove(encode(u)):
            return "diverges", "weight"
        if nf_flow.find(zero(u), depth=4, budget=10000 if j == 0 else 5000):
            return "diverges", "nf-flow"
    try:
        bits = normal_size.trees(zero(t), limit=30000).bits
    except (RecursionError, normal_size.Limit):
        return None
    require(0 < bits < 2**30020, "large tree bound")
    return "below", "dag"


def solve(pending, flow):
    import eager49
    import linear49
    from flip49 import FLIP
    g = groups(pending)
    results = {}
    for key in g:
        if result := early(parse(key)):
            results[key] = result
    todo = [b for b in g if b not in results and len(b) <= 57]
    left = set(literal49.flow(flow, todo, 8000, (2, 3, 4, 1, 11, 5, 13, 22, 6)))
    for b in set(todo)-left:
        results[b] = "diverges", "second-flow"
    report(len(g)-len(results), "before extra deciders")
    for key in g:
        if key not in results:
            if result := late(parse(key)):
                results[key] = result
    # Compare tables on the original set of relevant residuals.
    unresolved = [b for b in g if b not in results]
    report(len(unresolved), "before tables")
    operands = {b: parse(b)[1] for b in unresolved if eager49.relevant(parse(b))}
    report(len(operands), "relevant")
    for i, code in enumerate(eager49.TABLES, 1):
        prove = eager49.compile_table(code)
        for key, x in operands.items():
            if key not in results and prove((x, x)):
                results[key] = "diverges", "table-" + str(i)
    # A larger call budget and two extra policy batches for the final groups.
    import call_table
    for key in g:
        if key in results:
            continue
        x = zero(parse(key))
        p = call_table.search(x, False, 20000)
        if p:
            require(call_table.validate(x, p), "extra calls")
            require(p["rule"] in ("finite_calls", "cyclic_calls"), "call rule")
            results[key] = (("below", "finite-20k") if p["rule"] == "finite_calls"
                            else ("diverges", "cycle-20k"))
    for cap, rules in [(14000, (7, 9, 15, 17, 23, 24, 31, 32, 34)),
                       (30000, (2, 3, 4, 5, 6, 9, 13, 15, 32, 34))]:
        todo = [b for b in g if b not in results and len(b) <= 57]
        for j in range(0, len(todo), 20):
            part = todo[j:j+20]
            left = set(literal49.flow(flow, part, cap, rules))
            for b in set(part)-left:
                results[b] = "diverges", "flow-" + str(cap)
    for key in g:
        if key in results:
            continue
        if key == literal49.MELO:
            results[key] = "reference", "385"
        elif key == FLIP:
            results[key] = "below", "391"
        elif key == "0100011010000110011001100000011100111001111000110":
            from hits49 import families
            require(parse(key) == families()[43], "runtime E")
            results[key] = "below", "392-E"
        elif parse(key) == wrapper(linear49.DUP):
            results[key] = "below", "395"
        else:
            results[key] = "open", "-"
    report("groups", Counter(x[0] for x in results.values()))
    return {b: (*results[key], key) for key in g for b in g[key]}


def finish(names, pending, flow):
    results = solve(pending, flow)
    counts, tagged = Counter(), Counter()
    require(len(names) == 455033 and set(results) == set(pending), "coverage")
    for kernel in contexts(29, 1, 0):
        b = encode(wrapper(kernel))
        size = names.pop(b)
        if b in results:
            status, method, _ = results[b]
        elif size > 0:
            status, method = "below", "direct"
        else:
            status, method = "diverges", "flow"
        scope, argc = closed(kernel), arity(kernel)
        counts[scope, status] += 1
        if argc:
            tagged[scope, argc, status] += 1
    require(not names, "independent grammar")
    require(sum(tagged.values()) == 5107 and not any(
        k[-1] == "open" for k in tagged), "linear coverage")
    require(sum(n for k, n in counts.items() if k[-1] == "reference") == 1, "unique reference")
    report("all", counts)
    report("linear", tagged)
    report("last methods", Counter(m for _, m, _ in results.values()))
    print("blc", "reduct", "full", "method", sep="\t")
    for b in sorted(results):
        status, method, key = results[b]
        print(b, key, status, method, sep="\t")


if __name__ == "__main__":
    sys.setrecursionlimit(4000)
    require(len(sys.argv) == 2, "path to Lambweh")
    lamb = Path(sys.argv[1]).resolve()
    sys.path.insert(0, str(lamb))
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        names, pending = front(tmp, lamb)
        finish(names, pending, tmp / "flow")
