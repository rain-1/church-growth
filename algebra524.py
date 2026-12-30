"""Lazy saturation of a recursive application grammar. Report 524."""
from collections import defaultdict, deque
from dataclasses import dataclass

from flow518 import N, F, X, Limit, bound
from guard503 import _nonerasing, _obstruction
from negative42 import free
from symbolic import lam


@dataclass
class Grammar:
    heads: dict
    functions: dict
    calls: dict
    pumps: dict
    powers: set
    forced: set
    captures: dict
    factors: dict


def generate(t, depth, unroll, budget, observe, width=1, lazy=True, fold=0):
    """Saturate backwards from the probe. Truncation merges parameter addresses."""
    pool, keys, memo = {}, [], {}
    heads = defaultdict(dict)
    functions, calls, pumps = {}, {}, {}
    captures, factors, inbound = {}, {}, defaultdict(set)
    powers, active, done = set(), set(), set()
    producers = defaultdict(list)
    uses, parents = defaultdict(set), defaultdict(set)
    work, forced, trace = deque(), set(), set()
    fuel = 30 * budget

    def state(key):
        if key not in pool:
            if len(keys) >= budget:
                raise Limit
            pool[key] = len(keys)
            keys.append(key)
        return pool[key]

    def trim(i, k):
        if k <= 0:
            return 0
        if not keys[i][2]:
            return i
        if (i, k) not in memo:
            h, c, args = keys[i]
            memo[i, k] = state((h, c, tuple(trim(v, k-1) for v in args)))
        return memo[i, k]

    def symbol(kind, code, args):
        return state((kind, code, tuple(trim(v, depth) for v in args)))

    def need(z, path=False):
        # Only slots on the observation path demand their chain or power tails.
        if path and z not in trace:
            trace.add(z)
            work.append(("path", z))
        if z not in forced:
            forced.add(z)
            work.append(("need", z))

    def put(z, tag):
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise Limit
        if tag not in heads[z]:
            heads[z][tag] = None
            work.append(("tag", z, tag))

    def link(a, z):
        if z not in uses[a]:
            uses[a].add(z)
            need(a)
            for tag in heads[a]:
                put(z, tag)

    def capture(z, i, v):
        # Fold 1 merges closure slots. Fold 2 merges the bases of powers.
        if not (fold & (1 if i >= 0 else 2)) or v == N or not v:
            return v
        k = state(("e", i, (z,)))
        inbound[k].add(v)
        if k in forced:
            link(v, k)
        return k

    def visit(u, env):
        if type(u) == int:
            return env[u]
        if lam(u):
            live = free(u)
            e = tuple(v if i in live else 0 for i, v in enumerate(env))
            key = u, e
            if key not in functions:
                z = symbol("l", u, tuple(e[i] for i in sorted(live)))
                functions[key] = z
                captures[key] = tuple(capture(z, i, v) for i, v in enumerate(e))
                put(z, ("l", u, captures[key]))
            return functions[key]
        return act(visit(u[0], env), visit(u[1], env))

    def act(a, b):
        if (a, b) in calls:
            return calls[a, b]
        if a == N:
            if b == N or b in powers:
                z = b
            else:
                z = symbol("p", 0, (b,))
                powers.add(z)
                factors[z, b] = capture(z, -1, b)
                put(z, ("p", factors[z, b]))
        else:
            z = symbol("a", 0, (a, b))
            producers[z].append((a, b))
            if z in forced:
                work.append(("enable", a, b, z))
            if not lazy:
                need(z)
        calls[a, b] = z
        return z

    def fire(tag, b, z):
        if (tag, b, z) in done:
            return
        if len(done) > 2 * budget:
            raise Limit
        done.add((tag, b, z))
        if tag[0] == "l":
            link(visit(tag[1][0], (b,) + tag[2]), z)
        elif tag[0] == "n":
            factors[z, b] = capture(z, -1, b)
            put(z, ("p", factors[z, b]))
        elif tag[0] == "p":
            f = tag[1]
            y = b
            for _ in range(unroll):
                y = act(f, y)
            w = symbol("w", 0, (f, y))
            pumps[f, b] = w
            link(y, w)
            y = w
            for _ in range(width):
                y = act(f, y)
            link(y, w)
            link(w, z)
        elif tag[0] == "f":
            put(z, ("chain", b))

    def follow(tag):
        if tag[0] == ("chain" if observe else "p"):
            need(tag[1], True)

    for name in ("unused", "n", "f", "x"):
        i = state((name, 0, ()))
        if i:
            put(i, (name,))
    start = act(visit(t, ()), N)
    need(act(act(start, F), X) if observe else start, True)
    while work:
        item = work.popleft()
        k, a = item[:2]
        if k == "need":
            work.extend(("enable", x, y, a) for x, y in producers[a])
            for v in inbound[a]:
                link(v, a)
        elif k == "enable":
            _, a, b, z = item
            if (a, b) in active:
                continue
            active.add((a, b))
            need(a)
            parents[a].add((b, z))
            for tag in tuple(heads[a]):
                fire(tag, b, z)
        elif k == "path":
            for tag in heads[a]:
                follow(tag)
        else:
            tag = item[2]
            if a in trace:
                follow(tag)
            for z in uses[a]:
                put(z, tag)
            for b, z in parents[a]:
                fire(tag, b, z)
    return Grammar({a: set(tags) for a, tags in heads.items()},
                   functions, calls, pumps, powers, forced, captures, factors)


def check(t, g, unroll, observe, width=1):
    """Check all inclusions at demanded slots. The other slots denote top."""
    if free(t) or not 1 <= unroll <= 12 or N in g.powers or width not in (1, 2):
        return None

    def h(a):
        if a not in g.forced:
            raise Limit
        return g.heads.get(a, set())

    def app(a, b):
        return g.calls[a, b]

    def power_ok(z, b):
        v = g.factors[z, b]
        return (("p", v) in g.heads.get(z, ()) and
                (v == b or (v != N and v not in g.powers and
                            (v not in g.forced or h(b) <= h(v)))))

    def read(u, env):
        if type(u) == int:
            return env[u]
        if lam(u):
            e = tuple(v if i in free(u) else 0 for i, v in enumerate(env))
            z = g.functions[u, e]
            captured = g.captures[u, e]
            for v, k in zip(e, captured, strict=True):
                if v != k and (k == N or k in g.powers or k in g.forced and not h(v) <= h(k)):
                    raise Limit
            if z == N or z in g.powers or ("l", u, captured) not in g.heads.get(z, ()):
                raise Limit
            return z
        return app(read(u[0], env), read(u[1], env))

    try:
        if any((v,) not in g.heads.get(i, ()) or i in g.powers
               for i, v in ((N, "n"), (F, "f"), (X, "x"))):
            return None
        start = app(read(t, ()), N)
        final = app(app(start, F), X) if observe else start
        for (a, b), z in g.calls.items():
            if a == N:
                if b == N or b in g.powers:
                    if z != b:
                        return None
                elif z not in g.powers or not power_ok(z, b):
                    return None
                continue
            if z == N or z in g.powers:
                return None
            if z not in g.forced:
                continue
            for tag in h(a):
                if tag[0] == "l":
                    source = read(tag[1][0], (b,) + tag[2])
                    if not h(source) <= h(z):
                        return None
                elif tag == ("n",):
                    if not power_ok(z, b):
                        return None
                elif tag[0] == "p":
                    f = tag[1]
                    w = g.pumps[f, b]
                    if w == N or w in g.powers:
                        return None
                    y, v = b, w
                    for _ in range(unroll):
                        y = app(f, y)
                    for _ in range(width):
                        v = app(f, v)
                    if not (h(y) <= h(w) <= h(z) and h(v) <= h(w)):
                        return None
                elif tag == ("f",):
                    if ("chain", b) not in h(z):
                        return None
                elif tag != ("x",) and tag[0] != "chain":
                    return None

        rigid = _nonerasing(t)
        todo, seen = [final], set()
        while todo:
            a = todo.pop()
            if a in seen:
                continue
            seen.add(a)
            for tag in h(a):
                if observe:
                    if tag[0] == "chain":
                        todo.append(tag[1])
                elif tag[0] == "p":
                    todo.append(tag[1])
                elif tag[0] != "l" or not _obstruction(tag[1][0], float("-inf"), rigid):
                    return None
        return bound(g, final) if observe else "guard"
    except (Limit, KeyError, IndexError, TypeError, ValueError):
        return None


# Search depth, cutoff, budget, observe f/x, period, capture mask.
POLICIES = (
    (1, 1, 100, False, 1, 0), (1, 1, 100, False, 1, 1),
    (2, 2, 160, False, 1, 0), (2, 2, 160, False, 1, 1),
    (2, 2, 240, True, 2, 0), (2, 2, 240, True, 2, 1),
    (2, 2, 500, True, 1, 1), (3, 2, 700, True, 1, 3),
    (3, 2, 550, True, 2, 3), (4, 2, 700, True, 1, 0),
)


def prove(t, *, lazy=True, shared=True, parity=True):
    """Report a bounded record. Period two requires both parity branches."""
    if free(t):
        raise ValueError("closed sources only")
    for i, (d, u, budget, observe, width, mask) in enumerate(POLICIES):
        if not parity and width == 2:
            continue
        try:
            labels = []
            for j in range(width):
                g = generate(t, d, u+j, budget, observe, width, lazy, mask if shared else 0)
                z = check(t, g, u+j, observe, width)
                if z is None:
                    break
                labels.append(z)
            else:
                return f"{i}-" + "-".join(labels)
        except (Limit, RecursionError):
            continue


def controls():
    """Compare single-feature deletions only within the default successes."""
    import csv
    from pathlib import Path
    import blc

    for n in range(38, 42):
        counts = [0] * 4
        file = Path(__file__).parent / "results" / "round514" / f"after520-{n}.csv"
        with file.open() as src:
            for row in csv.DictReader(src):
                b = blc.parse(row["program"])
                if label := prove(b):
                    counts[0] += 1
                    if n == 38:
                        print(row["rank"], label, row["term"], flush=True)
                    for i, key in enumerate(("lazy", "shared", "parity"), 1):
                        counts[i] += not prove(b, **{key: False})
        print(n, *counts, flush=True)


if __name__ == "__main__":
    controls()
