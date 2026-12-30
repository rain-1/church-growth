"""Report 562. Exclude enumeration by a common head obstruction.

Pure Python 3.10+. Operates on untyped de Bruijn syntax from blc.py.
"""
import csv
from collections import Counter, defaultdict, deque
from functools import cache
from pathlib import Path

import blc
from sieve561 import closed, contract, lc

ATOM = "α"


def guarded(t):
    """Lambweh's guarded weight, with both operand paths inspected."""
    def weight(u, depth, env):
        if type(u) is int:
            if depth >= env[u]:
                raise ValueError
            return 0
        if len(u) == 1:
            return 1 + weight(u[0], depth+1, (depth+1,) + env)
        a, b = (weight(v, depth-1, env) for v in u)
        return max(0, a-1, b-1)
    try:
        return weight(t, 0, ()) == 0
    except ValueError:
        return False


def exchange(t):
    """Recognize F F with F x = x (G x) (K x), G an exchange or identity."""
    if type(t) is int or len(t) != 2:
        return False
    if t[0] == ((0, 0),) or t[0] == t[1]:
        f = t[1]
    else:
        return False
    if type(f) is int or len(f) != 1:
        return False
    x, y, z = "x", "y", "z"
    body = lc.subst(f[0], x)
    if type(body) != tuple or len(body) != 2 or body[1] != (x,):
        return False
    if type(body[0]) != tuple or len(body[0]) != 2 or body[0][0] != x:
        return False
    probe = lc.app(body[0][1], y, z)
    for _ in range(12):
        if probe in (lc.app(x, y, z), lc.app(x, z, y)):
            return True
        op, args = probe, []
        while type(op) == tuple and len(op) == 2:
            args.append(op[1])
            op = op[0]
        if not args or type(op) != tuple:
            return False
        probe = lc.app(lc.subst(op[0], args.pop()), *reversed(args))
    return False


@cache
def arity(t):
    if type(t) is int:
        return t + 1
    if t == ATOM:
        return 0
    if len(t) == 1:
        return max(0, arity(t[0])-1)
    return max(arity(t[0]), arity(t[1]))


def closure(t, env):
    return t, env[:arity(t)]


def flow(root, depth, limit=4000):
    """Return work count if no weak head is possible. Else return None.

    At fixed depth the variable address is the truncated argument closure,
    forwarding a variable directly to its existing address. Sets are dicts
    for deterministic queue order.
    """
    pending = defaultdict(dict)
    returns = defaultdict(dict)
    clients = defaultdict(dict)
    work = deque()

    def emit(target, value):
        if value not in returns[target]:
            returns[target][value] = None
            for event in clients[target]:
                work.append((event, value))

    def link(source, event):
        if event in clients[source]:
            return
        if source not in returns and source[0] != "slot":
            work.append((("run", source), None))
        clients[source][event] = None
        for value in returns[source]:
            work.append((event, value))

    @cache
    def truncate(arg, k):
        if k < 0:
            return None
        u, env = arg
        return u, tuple(truncate(a, k-1) for a in env)

    link(closure(root, ()), ("root", None))
    steps = 0
    while work:
        (mode, node), value = work.popleft()
        steps += 1
        if steps > limit:
            return None
        if mode == "root":
            return None
        if mode == "copy":
            emit(node, value)
            continue

        u, env = node
        if mode == "run":
            if type(u) is int:
                slot = ("slot", env[u])
                link(slot, ("copy", node))
                for arg in pending[slot]:
                    link(arg, ("copy", slot))
            elif u == ATOM or len(u) == 1:
                emit(node, node)
            else:
                link(closure(u[0], env), ("apply", node))
        elif mode == "apply":
            f, captured = value
            if f == ATOM:
                emit(node, value)
                continue
            if type(u[1]) is int:
                address = env[u[1]]
            else:
                arg = closure(u[1], env)
                address = truncate(arg, depth)
                slot = ("slot", address)
                pending[slot][arg] = None
                if slot in returns:
                    link(arg, ("copy", slot))
            link(closure(f[0], (address,)+captured), ("copy", node))
        else:
            raise AssertionError(mode)
    return steps


def classify(t):
    """None means no proof. Every other return excludes enumeration."""
    if not closed(t):
        raise ValueError("expected closed syntax")
    if guarded(t):
        return "guarded"
    if len(t) == 2 and guarded((t[0], contract(t[1]))):
        return "guarded-operand"
    if exchange(t):
        return "exchange"
    for k in range(6):
        if flow((t, ATOM), k):
            return f"flow-{k}"


def main():
    assert not guarded((lc.I, lc.I))
    assert guarded((((0, 0),), ((0, 0),)))
    assert not flow((lc.I, ATOM), 0)
    assert not flow((lc.K, ATOM), 1)
    assert not flow((lc.I, ATOM), 0, 1)
    assert not exchange((lc.K, lc.K))
    path = Path(__file__).parent / "results" / "choice561" / "remaining.csv"
    totals = defaultdict(Counter)
    with path.open() as f:
        for row in csv.DictReader(f):
            t = blc.parse(row["program"])
            tag = classify(t)
            totals[int(row["bits"])][tag or "open"] += 1
            if tag == "exchange":
                print("Exchange", row["rank"], row["program"])
    for n, expected in ((40, 77), (41, 69)):
        counts = totals[n]
        print(n, dict(sorted(counts.items())))
        assert counts.total() - counts["open"] == expected


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    main()
