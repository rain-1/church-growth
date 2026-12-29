"""Automatic recursive type synthesis. See report 432 and semantic_check.py."""
from collections import deque
import json
import sys

from semantic_check import Limit, develop, replay, validate
from verify_61 import parse


def infer(t, context=0, budget=5000, *, iterate=False, rigid=False):
    """Emit one candidate of each polarity, with a derivation tree shared by both."""
    todo = deque()
    lower, upper, succ, pred = [], [], [], []
    functions, calls, instances, syntax = {}, {}, {}, {}

    def fresh():
        i = len(lower)
        if i >= budget:
            raise Limit
        for array in (lower, upper, succ, pred):
            array.append(set())
        return i

    def build(u, env, site, history):
        if type(u) is int:
            if not 1 <= u <= len(env):
                raise ValueError("unbound variable")
            return env[u-1]
        z = fresh()
        if len(u) == 1:
            functions[z] = u[0], env, site
            instances[z] = {}
            todo.append(("offer", z, z))
        else:
            f = build(u[0], env, 2*site, history)
            a = build(u[1], env, 2*site+1, history)
            calls[z] = a, z, site, history
            syntax[z] = f, a
            todo.append(("need", f, z))
        return z

    def instance(label, key):
        row = instances[label]
        if key not in row:
            u, env, site = functions[label]
            a = fresh()
            b = build(u, (a,)+env, 2*site, key)
            row[key] = a, b
        return row[key]

    def match(label, request):
        x, y, site, history = calls[request]
        a, b = instance(label, ((site,)+history)[:context])
        todo.append(("sub", x, a))
        todo.append(("sub", b, y))

    # Reserve 0 for an optional arbitrary neutral, never for a free unknown.
    neutral = fresh()
    root = build(t, (neutral,) if rigid else (), 1, ())
    carrier = None
    if iterate:
        carrier = fresh()
        calls[carrier] = carrier, carrier, 0, ()
        todo.append(("need", root, carrier))
    steps = 0
    while True:
        while todo:
            kind, i, j = todo.popleft()
            steps += 1
            if steps > budget:
                raise Limit
            if kind == "offer":
                if j in lower[i]:
                    continue
                lower[i].add(j)
                for k in upper[i]:
                    match(j, k)
                todo.extend(("offer", u, j) for u in succ[i])
            elif kind == "need":
                if j in upper[i]:
                    continue
                upper[i].add(j)
                for k in lower[i]:
                    match(k, j)
                todo.extend(("need", u, j) for u in pred[i])
            elif i != j and j not in succ[i]:
                succ[i].add(j)
                pred[j].add(i)
                todo.extend(("offer", j, u) for u in lower[i])
                todo.extend(("need", i, u) for u in upper[j])
        # Every lambda needs a body derivation, even without any calls.
        pending = [i for i in instances if not instances[i]]
        if not pending:
            break
        for i in pending:
            instance(i, ())

    def tree(u, z):
        if type(u) is int:
            return None
        if len(u) == 1:
            return [z, [[a, tree(u[0], b)] for a, b in instances[z].values()]]
        f, a = syntax[z]
        return [z, tree(u[0], f), tree(u[1], a)]

    derivation = tree(t, root)
    for kind in ("join", "meet"):
        if kind == "join":
            rows = [sorted(row) for row in lower]
        else:
            rows = [sorted({calls[j][:2] for j in row}) for row in upper]
        proof = dict(kind=kind, tree=derivation, rows=rows, carrier=carrier)
        try:
            stats = validate(t, proof, iterate=iterate, rigid=rigid)
        except ValueError as exc:
            if str(exc) != "negative recursive type":
                raise
            continue
        yield proof, dict(stats, context=context, steps=steps)


def attempts(t, *, contexts=(0, 1), passes=6, budget=5000, iterate=False, rigid=False):
    """Each emitted result is positive. Resource limits have no negative meaning."""
    for k in range(passes+1):
        for context in contexts:
            try:
                for proof, stats in infer(t, context, budget, iterate=iterate, rigid=rigid):
                    yield dict(proof=proof, passes=k), stats
            except (RecursionError, Limit):
                continue
        if k == passes:
            break
        try:
            u = develop(t)
            if u == t:
                break
            t = u
        except (RecursionError, Limit):
            break


def search(bits, **options):
    return next(attempts(parse(bits), **options), None)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--iterate", action="store_true")
    parser.add_argument("--replay", metavar="FILE")
    args = parser.parse_args()
    if args.replay:
        with open(args.replay) as stream:
            proof = json.load(stream)
    else:
        hit = search(args.bits, iterate=args.iterate)
        if not hit:
            print("unknown", file=sys.stderr)
            sys.exit(1)
        proof = hit[0]
    stats = replay(args.bits, proof, iterate=args.iterate)
    print("iterator" if args.iterate else "normalizes", stats, file=sys.stderr)
    print(json.dumps(proof, separators=(",", ":")))
