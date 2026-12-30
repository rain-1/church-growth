"""Build, then check, a recursive grammar of closures and powers. Report 518."""
from collections import defaultdict, deque
from dataclasses import dataclass

from guard503 import _nonerasing, _obstruction
from negative42 import free
from symbolic import lam
from screen37 import simplify


class Limit(Exception):
    pass


@dataclass
class Grammar:
    # Names are integers. No equality of represented terms is implied.
    heads: dict
    functions: dict
    calls: dict
    pumps: dict
    powers: set


N, F, X = 1, 2, 3


def generate(t, depth, unroll, budget, observe):
    """Truncate only the search keys, retaining the full production at each key."""
    pool = {}
    keys = []
    work = deque()
    access = defaultdict(set)
    edge = defaultdict(set)
    heads = defaultdict(dict)
    functions, calls, pumps, memo = {}, {}, {}, {}
    powers = set()
    done = set()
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

    def put(z, tag):
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise Limit
        if tag not in heads[z]:
            heads[z][tag] = None
            work.append((z, tag))

    def link(a, b):
        if a != b and b not in edge[a]:
            edge[a].add(b)
            for tag in heads[a]:
                put(b, tag)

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
                put(z, ("l", u, e))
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
                put(z, ("p", b))
            calls[a, b] = z
        else:
            z = symbol("a", 0, (a, b))
            calls[a, b] = z
            access[a].add((b, z))
            for tag in tuple(heads[a]):
                fire(tag, b, z)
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
            put(z, ("p", b))
        elif tag[0] == "p":
            f = tag[1]
            y = b
            for _ in range(unroll):
                y = act(f, y)
            w = symbol("w", 0, (f, y))
            pumps[f, b] = w
            link(y, w)
            link(act(f, w), w)
            link(w, z)
        elif tag[0] == "f":
            put(z, ("chain", b))

    for name in ("unused", "n", "f", "x"):
        i = state((name, 0, ()))
        if i:
            put(i, (name,))
    root = act(visit(t, ()), N)
    if observe:
        act(act(root, F), X)
    while work:
        a, tag = work.popleft()
        for z in edge[a]:
            put(z, tag)
        for b, z in tuple(access[a]):
            fire(tag, b, z)
    return Grammar({a: set(tags) for a, tags in heads.items()}, functions, calls, pumps, powers)


def check(t, g, unroll, observe):
    """Check all rule obligations without truncation, a worklist or search keys."""
    if free(t) or not 1 <= unroll <= 12 or N in g.powers:
        return None

    def h(a):
        return g.heads.get(a, set())

    def app(a, b):
        return g.calls[a, b]

    def read(u, env):
        if type(u) == int:
            return env[u]
        if lam(u):
            e = tuple(v if i in free(u) else 0 for i, v in enumerate(env))
            z = g.functions[u, e]
            if z == N or z in g.powers or ("l", u, e) not in h(z):
                raise Limit
            return z
        return app(read(u[0], env), read(u[1], env))

    try:
        if any((v,) not in h(i) or i in g.powers
               for i, v in ((N, "n"), (F, "f"), (X, "x"))):
            return None
        start = app(read(t, ()), N)
        if observe:
            final = app(app(start, F), X)
        for (a, b), z in g.calls.items():
            if a == N:
                if b == N or b in g.powers:
                    if z != b:
                        return None
                elif z not in g.powers or ("p", b) not in h(z):
                    return None
                continue
            if z == N or z in g.powers:
                return None
            for tag in h(a):
                if tag[0] == "l":
                    source = read(tag[1][0], (b,) + tag[2])
                    if not h(source) <= h(z):
                        return None
                elif tag == ("n",):
                    if ("p", b) not in h(z):
                        return None
                elif tag[0] == "p":
                    f = tag[1]
                    w = g.pumps[f, b]
                    if w == N or w in g.powers:
                        return None
                    y = b
                    for _ in range(unroll):
                        y = app(f, y)
                    if not (h(y) <= h(w) <= h(z) and h(app(f, w)) <= h(w)):
                        return None
                elif tag == ("f",):
                    if ("chain", b) not in h(z):
                        return None
                elif tag != ("x",) and tag[0] != "chain":
                    return None
    except (Limit, KeyError, IndexError, TypeError):
        return None

    # No distinguished numeral variable inside the original source code.
    rigid = _nonerasing(t)
    todo, seen = [start], set()
    while todo:
        a = todo.pop()
        if a in seen:
            continue
        seen.add(a)
        for tag in h(a):
            if tag[0] == "p":
                todo.append(tag[1])
            elif tag[0] != "l" or not _obstruction(tag[1][0], float("-inf"), rigid):
                if observe:
                    return bound(g, final)
                return None
    return "guard"


def bound(g, final):
    # Only paths of unary f's ending at x matter. Remove unproductive cycles.
    back = defaultdict(set)
    good = set()
    for a, tags in g.heads.items():
        for tag in tags:
            if tag == ("x",):
                good.add(a)
            if tag[0] == "chain":
                back[tag[1]].add(a)
    todo = list(good)
    while todo:
        for a in back[todo.pop()]:
            if a not in good:
                good.add(a)
                todo.append(a)
    if final not in good:
        return "miss"
    memo, visiting = {}, set()

    def longest(a):
        if a in visiting:
            raise Limit
        if a not in memo:
            visiting.add(a)
            memo[a] = max((1 + longest(tag[1]) for tag in g.heads[a]
                           if tag[0] == "chain" and tag[1] in good), default=0)
            visiting.remove(a)
        return memo[a]

    try:
        return f"cap{longest(final)}"
    except Limit:
        return None


POLICIES = ((1, 1, 420, True), (2, 2, 650, True),
            (3, 2, 700, True), (3, 3, 750, False),
            (4, 4, 780, True), (4, 5, 1800, True), (5, 3, 2500, False),
            (2, 2, 750, True), (3, 3, 1400, True))


def prove(t):
    if free(t):
        raise ValueError("closed sources only")
    for i, (d, u, budget, observe) in enumerate(POLICIES):
        if i == 7:
            original, t = t, simplify(t)
            if t == original:
                break
        try:
            g = generate(t, d, u, budget, observe)
            if why := check(t, g, u, observe):
                return f"{i}-{why}"
        except (Limit, RecursionError):
            continue
