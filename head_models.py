"""Adapted from rain-1/lambweh at 4fad227. See report 154."""

from collections import defaultdict
from itertools import product

from blc import parse
from head_stack import trace


def free(t):
    if isinstance(t, int):
        return {t}
    if len(t) == 1:
        return {i - 1 for i in free(t[0]) if i}
    return free(t[0]) | free(t[1])


def lambdas(t):
    if isinstance(t, int):
        return []
    return ([t] if len(t) == 1 else []) + [a for u in t for a in lambdas(u)]


def algebra(bits, proof):
    if proof.get("rule") != "algebra":
        return False
    steps = proof["steps"]
    if type(steps) != int or not 0 <= steps <= 64:
        return False
    states = list(trace(parse(bits), steps + 1))
    if len(states) != steps + 1:
        return False
    t = states[-1]
    app, le, labels = proof["app"], proof["le"], proof["labels"]
    n = len(app)
    if not 2 <= n <= 16:
        return False
    R = range(n)
    if len(le) != n or any(len(row) != n for row in app + le):
        return False
    if any(type(x) != int or x not in R for row in app for x in row):
        return False
    if any(type(x) != bool for row in le for x in row):
        return False
    for x, y, z in product(R, repeat=3):
        if not le[x][x] or (x and le[x][0]):
            return False
        if le[x][y] and (not le[app[x][z]][app[y][z]] or (le[y][z] and not le[x][z])):
            return False
    terms = list(dict.fromkeys(lambdas(t)))
    if len(terms) != len(labels):
        return False
    table = {}
    for lam, row in zip(terms, labels, strict=True):
        indices = sorted(free(lam))
        if len(row) != n ** len(indices) or any(
            type(v) != int or not 0 < v < n for v in row
        ):
            return False
        for env, v in zip(product(R, repeat=len(indices)), row, strict=True):
            table[lam, env] = v

    def value(u, env):
        if isinstance(u, int):
            return env[u]
        if len(u) == 1:
            return table[u, tuple(env[i] for i in sorted(free(u)))]
        return app[value(u[0], env)][value(u[1], env)]

    for (lam, values), v in table.items():
        env = {i + 1: x for i, x in zip(sorted(free(lam)), values, strict=True)}
        for a in R:
            if not le[value(lam[0], {**env, 0: a})][app[v][a]]:
                return False
    return value(t, {}) == 0


def validate(code, k, active, values, transfers):
    root = (0, (), ())
    if root not in active or values.get(root):
        raise ValueError("missing root or possible WHNF")

    def include(src, dst):
        if src not in active or not values.get(src, set()) <= values.get(dst, set()):
            raise ValueError("unproved flow inclusion")

    for site in active:
        i, env, ctx = site
        node = code[i]
        if isinstance(node, int):
            if not values.get(env[node], set()) <= values.get(site, set()):
                raise ValueError("missing variable value")
        elif len(node) == 1:
            if (i, env) not in values.get(site, set()):
                raise ValueError("missing lambda")
        else:
            fn = (node[0], env, ctx)
            if fn not in active:
                raise ValueError("missing function")
            for lam, captured in values.get(fn, set()):
                (body,) = code[lam]
                call_context = ((i,) + ctx)[:k]
                address = transfers[site, (lam, captured)]
                include((node[1], env, ctx), address)
                include((body, (address,) + captured, call_context), site)


def analyze(t, k=0, budget=10000, mode=0):
    code = []

    def compile_term(x):
        i = len(code)
        code.append(None)
        code[i] = x if isinstance(x, int) else tuple(map(compile_term, x))
        return i

    compile_term(t)
    root = (0, (), ())
    todo = [root]
    edges = defaultdict(set)
    calls = defaultdict(set)
    values = defaultdict(set)
    active = set()
    transfers = {}
    pending = []

    def edge(src, dst):
        if dst in edges[src]:
            return
        edges[src].add(dst)
        pending.extend((dst, v) for v in values[src])
        if len(src) == 3 and src not in active:
            todo.append(src)

    def call(site, value):
        i, env, ctx = site
        f, captured = value
        suffix = ((i,) + ctx)[:k]
        address = (f, suffix)
        operand = code[code[i][1]]
        if mode:
            if isinstance(operand, int):
                address = env[operand]
            else:
                origin = captured if mode == 2 else env
                path = origin[0][1] if origin else ()
                if mode >= 3:
                    path = tuple(a[1][0] if a[1] else -1 for a in captured + env) + ctx
                if mode != 1:
                    address = (f, ((i,) + path)[:k])
        transfers[site, value] = address
        edge((code[i][1], env, ctx), address)
        edge((code[f][0], (address,) + captured, suffix), site)

    for cost in range(budget):
        if values[root]:
            return None
        if todo:
            site = todo.pop()
            if site in active:
                continue
            active.add(site)
            i, env, ctx = site
            term = code[i]
            if isinstance(term, int):
                edge(env[term], site)
            elif len(term) == 1:
                pending.append((site, (i, env)))
            else:
                fn = (term[0], env, ctx)
                calls[fn].add(site)
                todo.append(fn)
                for v in values[fn]:
                    call(site, v)
        elif pending:
            site, v = pending.pop()
            if v in values[site]:
                continue
            values[site].add(v)
            pending.extend((dst, v) for dst in edges[site])
            for caller in calls[site]:
                call(caller, v)
        else:
            validate(code, k, active, values, transfers)
            return {"rule": "flow", "k": k, "states": len(active), "work": cost}
