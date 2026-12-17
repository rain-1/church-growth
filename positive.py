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


N, RIGID, AFFINE, NORMAL, SAFE, WRAPPED = range(6)
POLICIES = ("lazy", "constant", "early", "affine", "safe")


EXTRA = ("orbit", "wrapped", "numeric", "neutral", "arrows", "wide", "linear")


def attempt(t, policy, limit):
    if policy == "rank":
        from rank import prove
        return prove(t)
    if policy == "words":
        from words import prove
        return prove(t)
    if policy == "closure":
        from closure import prove
        return prove(t)
    if policy == "orbits":
        from orbits import prove
        return prove(t, limit)
    if policy == "families":
        from families import prove
        return prove(t, limit)
    nodes = [("number",), ("rigid",), ("affine",), ("normal",), ("safe",), ("wrapped",)]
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
        try:
            result = fn(*args)
        finally:
            pending.remove(key)
        table[key] = result
        return result

    def read(v, env):
        if type(v) == int:
            return env[v]
        if len(v) == 1:
            abstract = policy == "affine" or (
                policy == "linear" and type(v[0]) == tuple and len(v[0]) == 1)
            if abstract and not free(v) and affine(v):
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
        if x > WRAPPED and nodes[x][0] != "arrow":
            prove(("normal", x), body, x)

    def body(x):
        if nodes[x][0] == "constant":
            normal(nodes[x][1])
        else:
            normal(apply(x, RIGID))

    def apply(f, x):
        return prove((f, x), action, f, x)

    def check(x, target):
        if x == target:
            return
        if target == NORMAL:
            normal(x)
        elif target == SAFE:
            normal(apply(x, NORMAL))
        elif target == WRAPPED:
            while nodes[x][0] == "constant":
                x = nodes[x][1]
            if x not in (RIGID, WRAPPED):
                raise Unknown
        elif nodes[target][0] == "arrow":
            normal(x)
            _, domain, codomain = nodes[target]
            check(apply(x, domain), codomain)
        else:
            raise Unknown

    def widen(g, x, first):
        # Check the first image and then a fresh arbitrary member.
        j = intern(("arrow", RIGID, RIGID))
        jj = intern(("arrow", j, j))
        targets = {
            "neutral": [j, NORMAL],
            "arrows": [jj, j, SAFE, NORMAL],
            "numeric": [intern(("arrow", N, j)), j, NORMAL],
            "wrapped": [intern(("arrow", WRAPPED, WRAPPED)), WRAPPED, NORMAL],
            "wide": [NORMAL, SAFE, j],
            "linear": [AFFINE, NORMAL],
        }
        for target in targets[policy]:
            try:
                check(first, target)
                check(apply(g, target), target)
            except Unknown:
                continue
            invariant.append((g, x, target))
            return target
        raise Unknown

    def action(f, x):
        if policy in EXTRA:
            if f == WRAPPED:
                normal(x)
                return WRAPPED
            if f == NORMAL and x == RIGID:
                return NORMAL
            if nodes[f][0] == "arrow":
                _, domain, codomain = nodes[f]
                check(x, domain)
                return codomain
            if f == N and nodes[x][0] == "arrow" and nodes[x][1] == nodes[x][2]:
                return x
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
        if policy == "orbit":
            # A finite transient followed by an abstract cycle. Forget
            # the phase only after proving all positive phases normalize.
            seen = set()
            phase = y
            while phase not in seen:
                if len(seen) >= 64:
                    raise Unknown
                seen.add(phase)
                normal(phase)
                phase = apply(g, phase)
            invariant.append((g, x, len(seen)))
            return NORMAL
        if policy in EXTRA and y != x:
            return widen(g, x, y)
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
        if policy in ("affine", "linear") and len(t) == 1:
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


ALL = POLICIES + EXTRA + ("families", "orbits", "closure", "words", "rank")


def search(t, limit=3000, policies=ALL):
    for policy in policies:
        p = attempt(t, policy, limit)
        if p:
            return p


def validate(t, proof):
    policy = proof.get("policy")
    return policy in ALL and attempt(t, policy, 3000) == proof
