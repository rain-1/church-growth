"""Upper bounds below listBits. See report 658.

Use the call/return events of positive.attempt to retain proof dependencies
including hits in the prover's own cache. Never infer a bound from an
unfinished proof or from a size sample.
"""
import csv
import sys
import types
from collections import Counter

import blc
import positive
import positive654


def replay(t, policy):
    """Observe the completed proof DAG, including memo uses."""
    if policy not in positive654.POLICIES:
        return None
    code, = [c for c in positive.attempt.__code__.co_consts
             if isinstance(c, types.CodeType) and c.co_name == "prove"]
    stack = []
    deps = {}
    root = {}

    def record(frame, event, result):
        if frame.f_code is positive.attempt.__code__ and event == "return":
            root.update(frame.f_locals)
        if frame.f_code is code:
            if event == "call":
                stack.append([])
            elif event == "return":
                children = stack.pop()
                env = frame.f_locals
                key = env["key"]
                if key in env["table"]:
                    deps.setdefault(key, children)
                    if stack:
                        stack[-1].append(key)

    old = sys.getprofile()
    try:
        sys.setprofile(record)
        proof = positive.attempt(t, policy, 3000)
    finally:
        sys.setprofile(old)

    if not proof or proof["rule"] != "iterate_classes":
        return None
    nodes, table = root["nodes"], root["table"]
    if stack or list(deps) != list(table) or not positive.validate(t, proof):
        return None
    return nodes, table, deps


def detail(t, policy):
    """0 unchanged controls, 1 elementary, 2 fixed tower chain, >2 unknown."""
    graph = replay(t, policy)
    if graph is None:
        return None
    nodes, table, deps = graph
    levels = {}

    def data(i):
        tag = nodes[i][0]
        if tag in ("number", "iterate"):
            return False
        if tag == "lambda":
            return all(data(v) for v in nodes[i][2])
        if tag == "constant":
            return data(nodes[i][1])
        return True

    for key, result in table.items():
        f, x = key
        k = max((levels[child] for child in deps[key]), default=0)
        if f == positive.N and nodes[x][0] in ("number", "iterate"):
            k = max(1, k)
        if f != "normal" and nodes[f][0] == "iterate":
            g = nodes[f][1]
            if not deps[key] or deps[key][0] != (g, x):
                return None
            # A data-only boundary cannot pass a new counter to the next lap.
            # Orbit forgets its actual phase and numeric has a query profile.
            carries = policy in ("numeric", "orbit") or not data(result)
            if k and carries:
                k += 1
                # The exact-state rule pays its first transition just once.
                if (policy == "lazy" and deps[key] == [(g, x), (g, result)]
                        and table[g, x] == table[g, result] == result):
                    k = max(levels[g, x], levels[g, result] + 1)
        levels[key] = k
    return max(levels.values(), default=0)


def classify(t):
    """Return one of three sufficient bounds for a closed term or None."""
    if positive.free(t):
        return None
    for policy in positive654.POLICIES:
        if not positive.attempt(t, policy, 3000):
            continue
        k = detail(t, policy)
        if k is not None and k <= 2:
            return ("fixed", "elementary", "towers")[k]


def audit(path="results/size652/exceptions.csv"):
    """Audit the original core-policy records, using their representatives."""
    counts = Counter()
    with open(path) as src:
        for r in csv.DictReader(src):
            n = len(r["program"])
            if n > 28 or not r["method"].endswith("/iterate_classes"):
                continue
            t = blc.parse(r["representative"])
            k = classify(t)
            if not k or (r["program"] != r["representative"]
                         and not classify(blc.parse(r["program"]))):
                raise ValueError(r)
            counts[n, k] += 1
    return counts


if __name__ == "__main__":
    counts = audit()
    print("bits fixed elementary towers")
    for n in sorted({i for i, _ in counts}):
        print(n, *(counts[n, k] for k in ("fixed", "elementary", "towers")))
