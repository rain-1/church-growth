"""Check signed semantic arrow certificates. One-based de Bruijn syntax.

All proofs are for full beta normalization. No type graph search occurs here.
"""
from relay49 import lam, subst
from verify_61 import parse, require


class Limit(Exception):
    """No conclusion within the search budget."""


def develop(t, limit=300):
    """One deterministic compatible beta pass, contracting on the way out."""
    def occurrences(u, i):
        if type(u) is int:
            return int(u == i)
        return sum(occurrences(v, i+(len(u) == 1)) for v in u)

    def visit(u):
        if type(u) is int:
            return u, 1
        if len(u) == 1:
            a, n = visit(u[0])
            return (a,), n+1
        a, m = visit(u[0])
        b, n = visit(u[1])
        if m+n > limit:
            raise Limit
        if lam(a):
            k = occurrences(a[0], 1)
            size = m-1 + k*(n-1)
            if size > limit:
                raise Limit
            return subst(a[0], b), size
        return (a, b), m+n+1

    return visit(t)[0]


def balanced(graph):
    """Check variance using two traversals, without relying on solver annotations."""
    n = len(graph)
    transpose = [[] for _ in graph]
    for v, edges in enumerate(graph):
        for u, flip in edges:
            transpose[u].append((v, flip))
    seen = set()
    order = []
    for root in range(n):
        stack = [(root, False)]
        while stack:
            v, post = stack.pop()
            if post:
                order.append(v)
            elif v not in seen:
                seen.add(v)
                stack.append((v, True))
                stack.extend((u, False) for u, _ in graph[v])
    seen.clear()
    cyclic = []
    for root in reversed(order):
        if root in seen:
            continue
        colors = {root: 0}
        stack = [root]
        while stack:
            v = stack.pop()
            for u, flip in transpose[v]:
                if u in seen:
                    continue
                sign = colors[v] ^ flip
                if u in colors:
                    require(colors[u] == sign, "negative recursive type")
                else:
                    colors[u] = sign
                    stack.append(u)
        seen.update(colors)
        if len(colors) > 1 or (root, 0) in graph[root]:
            cyclic.append(len(colors))
    return sorted(cyclic)


def validate(t, proof, *, iterate=False, rigid=False):
    """Optional rigid slot 0 represents one arbitrary normalized neutral."""
    kind = proof["kind"]
    require(kind in ("join", "meet"), "equations")
    join = kind == "join"
    n = len(proof["rows"])

    def slot(i):
        require(type(i) is int and 0 <= i < n, "bad slot")
        return i

    rows = []
    for row in proof["rows"]:
        if join:
            rows.append({slot(v) for v in row})
        else:
            rows.append({(slot(a), slot(b)) for a, b in row})

    def sub(i, j):
        if join:
            return rows[i] <= rows[j]
        return rows[i] >= rows[j]

    lambdas = {}
    uses = []

    def walk(u, env, node):
        if type(u) is int:
            require(1 <= u <= len(env) and node is None, "scope")
            return env[u-1]
        if len(u) == 2:
            z, left, right = node
            f = walk(u[0], env, left)
            a = walk(u[1], env, right)
            uses.append((f, a, slot(z)))
            return z
        z, branches = node
        slot(z)
        require(type(branches) is list and branches and z not in lambdas, "missing or repeated binder")
        arrows = lambdas[z] = set()
        for a, body in branches:
            b = walk(u[0], (slot(a),)+env, body)
            arrows.add((a, b))
        if join:
            require(z in rows[z], "lambda injection")
        else:
            for a, b in rows[z]:
                require(any(sub(a, x) and sub(y, b) for x, y in arrows),
                        "unsupported arrow")
        return z

    root = walk(t, (slot(0),) if rigid else (), proof["tree"])
    if iterate:
        h = slot(proof["carrier"])
        uses.append((root, h, h))
    else:
        require(proof["carrier"] is None, "wrong goal")
    graph = []
    for row in rows:
        branches = set()
        if join:
            for i in row:
                require(i in lambdas, "unknown closure")
                branches.update(lambdas[i])
        else:
            branches = row
        graph.append({edge for x, y in branches for edge in ((x, 1), (y, 0))})
    components = balanced(graph)
    for f, a, b in uses:
        if join:
            for i in rows[f]:
                require(any(sub(a, x) and sub(y, b) for x, y in lambdas[i]),
                        "uncovered call")
        else:
            require((a, b) in rows[f], "missing demand")
    return {"variables": n, "applications": len(uses), "cycles": components}


def replay(bits, witness, *, iterate=False):
    t = parse(bits)
    count = witness["passes"]
    require(type(count) is int and 0 <= count <= 6, "pass count")
    for _ in range(count):
        t = develop(t)
    return validate(t, witness["proof"], iterate=iterate)
