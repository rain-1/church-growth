"""Check full normalization by abstract evaluation of positive iterates.

Abstract values are interned. Each memo entry is proved before use.
An unfinished inductive premise, an exhausted budget or a cycle is unknown.
"""


def affine(t):
    def uses(u, i):
        if type(u) == int:
            return int(u == i)
        return sum(uses(c, i + (len(u) == 1)) for c in u)

    return type(t) == int or ((len(t) == 2 or uses(t[0], 0) <= 1)
                              and all(map(affine, t)))


def free(t):
    if isinstance(t, int):
        return {t}
    if len(t) == 1:
        return {i - 1 for i in free(t[0]) if i}
    return free(t[0]) | free(t[1])


def literal(t):
    if type(t) != tuple or len(t) != 1:
        return False
    u = t[0]
    if type(u) != tuple or len(u) != 1:
        return False
    v = u[0]
    n = 0
    while type(v) == tuple and len(v) == 2 and v[0] == 1:
        n += 1
        v = v[1]
    return n > 0 and v == 0


class Unknown(Exception):
    pass


N, RIGID, AFFINE, NORMAL, SAFE = range(5)
POLICIES = ("lazy", "constant", "early", "affine", "safe")


def attempt(t, policy, limit):
    nodes = [("number",), ("rigid",), ("affine",), ("normal",), ("safe",)]
    ids = {}
    table = {}
    pending = set()
    invariant = []

    def prepare(term, env):
        # Lift out any independent subtree, including occurrences of captured
        # variables. Rebuild de Bruijn indices for the new environment.
        captures = []

        def walk(u, depth):
            if all(i >= depth for i in free(u)):
                value = read(u, (RIGID,) * depth + env)
                captures.append(value)
                return depth + len(captures) - 1
            if type(u) == int:
                return u
            return tuple(walk(v, depth + (len(u) == 1)) for v in u)

        return walk(term, 1), tuple(captures)

    def intern(v):
        if v not in ids:
            if len(nodes) >= 3 * limit:
                raise Unknown
            ids[v] = len(nodes)
            nodes.append(v)
        return ids[v]

    def prove(key, fn, *args):
        if key in table:
            return table[key]
        if key in pending or len(pending) + len(table) >= limit or len(pending) >= 160:
            raise Unknown
        pending.add(key)
        result = fn(*args)
        pending.remove(key)
        table[key] = result
        return result

    def read(v, env):
        if type(v) == int:
            return env[v]
        if len(v) == 1:
            if policy == "affine" and not free(v) and affine(v):
                return AFFINE
            if literal(v):
                return N
            if policy != "lazy" and 0 not in free(v[0]):
                x = read(v[0], (RIGID,) + env)
                return intern(("constant", x))
            if policy == "early":
                return intern(("lambda", *prepare(v[0], env)))
            width = 1 + max(free(v), default=-1)
            return intern(("lambda", v[0], env[:width]))
        return apply(read(v[0], env), read(v[1], env))

    def normal(x):
        if x not in (N, RIGID, AFFINE, NORMAL, SAFE):
            prove(("normal", x), body, x)

    def body(x):
        if nodes[x][0] == "constant":
            normal(nodes[x][1])
        else:
            normal(apply(x, RIGID))

    def apply(f, x):
        return prove((f, x), action, f, x)

    def action(f, x):
        if f in (N, AFFINE) and x == AFFINE:
            return AFFINE
        if f == N and x == SAFE:
            return SAFE
        if f == SAFE:
            normal(x)
            return NORMAL
        if f in (AFFINE, NORMAL):
            raise Unknown
        if f == RIGID:
            normal(x)
            return RIGID
        if f == N:
            if nodes[x][0] == "constant" or nodes[x] == ("lambda", 0, ()):
                return x
            if x == N or nodes[x][0] == "iterate":
                return x
            return intern(("iterate", x))
        if nodes[f][0] == "constant":
            return nodes[f][1]
        if nodes[f][0] == "lambda":
            _, term, env = nodes[f]
            return read(term, (x,) + env)
        # f is a positive composition power of a member of g. Prove
        # g(x) ⊆ y and g(y) ⊆ y by earlier completed applications.
        _, g = nodes[f]
        y = apply(g, x)
        if policy == "safe" and nodes[y][0] in ("constant", "safe"):
            normal(y)
            z = apply(g, SAFE)
            if nodes[z][0] not in ("constant", "safe"):
                raise Unknown
            normal(z)
            invariant.append((g, x, SAFE))
            return SAFE
        if policy == "constant" and nodes[y][0] in ("constant", "normal"):
            normal(y)
            normal(apply(g, NORMAL))
            invariant.append((g, x, NORMAL))
            return NORMAL
        z = apply(g, y)
        if z != y:
            # A lambda is beta-equivalent to its first composition power.
            if nodes[y][0] not in ("lambda", "constant") or nodes[z] != ("iterate", y):
                raise Unknown
            if apply(g, z) != z:
                raise Unknown
            y = z
        invariant.append((g, x, y))
        return y

    try:
        if free(t):
            raise ValueError("expected a closed function")
        if policy == "affine" and len(t) == 1:
            normal(read(t[0], (N,)))
        else:
            normal(apply(read(t, ()), N))
    except (Unknown, RecursionError):
        return
    return {
        "rule": "iterate_classes",
        "policy": policy,
        "values": len(nodes),
        "judgments": len(table),
        "invariants": len(invariant),
    }


def search(t, limit=3000):
    for policy in POLICIES:
        p = attempt(t, policy, limit)
        if p:
            return p


def validate(t, proof):
    policy = proof.get("policy")
    return policy in POLICIES and attempt(t, policy, 3000) == proof
