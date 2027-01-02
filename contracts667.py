"""Finite arrow contracts on full normal forms. See report 667."""
from functools import cache
from positive import free
from families import app, lam



class Limit(Exception):
    pass


@cache
def algebra(depth):
    # Bottom of the subtype order is a rigid head, top any normal form.
    q, top = 0, 1
    arrows = [None, None]
    @cache
    def sub(i, j):
        if i == q or j == top or i == j:
            return True
        if j == q or i == top:
            return False
        a, b = arrows[i]
        c, d = arrows[j]
        return sub(c, a) and sub(b, d)

    for _ in range(min(depth, 2)):
        arrows += [(a, b) for a in range(len(arrows)) for b in range(len(arrows)) if (a, b) not in arrows]
    if depth >= 3:
        for a in range(6, 38):
            for b in (0, 1, 2, 4):
                arrows.extend([(a, b),(b, a)])
            arrows.append((a, a))
    if depth >= 4:
        for a in range(2, 6):
            for _ in range(2):
                arrows.extend([(a, 0),(a, 1),(a, a),(0, a),(1, a)])
                a = len(arrows) - 5
    up = [sum(1 << j for j in range(len(arrows)) if sub(i, j)) for i in range(len(arrows))]
    @cache
    def act(a, b):
        if not b:
            return 0
        if a & 1:
            return up[q]
        x = 0
        for k, (domain, ran) in enumerate(arrows[2:], 2):
            if (a >> k) & 1 and (b >> domain) & 1:
                x |= up[ran]
        return x
    return arrows, up, act


def prove(t, depth=2, limit=11000, minimum=5, *, block=1, warm=0):
    """Retain closures for warm initial calls and between block boundaries (687)."""
    if block < 1 or warm < 0 or warm > minimum:
        raise ValueError((block, warm))
    if free(t) or not lam(t) or depth not in (2, 4) or minimum < 1:
        return False
    arrows, up, apply = algebra(depth)
    rigid = up[0]
    top = 1
    m = 'input'

    @cache
    def run(u, env):
        nonlocal limit
        limit -= 1
        if limit < 0:
            raise Limit
        if type(u) is int:
            return env[u]
        if lam(u):
            return 'abs', u[0], env
        return act(run(u[0], env), run(u[1], env))

    @cache
    def act(a, b):
        nonlocal limit
        limit -= 1
        if limit < 0:
            raise Limit
        if type(a) is int:
            return apply(a, types(b))
        if a == m:
            return 'loop', b
        if a[0] == 'abs':
            return run(a[1], (b,) + a[2])
        for _ in range(warm):
            b = act(a[1], b)
        return repeat(a[1], types(b), minimum-warm)

    @cache
    def repeat(a, v, start=minimum):
        seen = {}
        phases = []
        for j in range(100):
            if v in seen:
                k = seen[v]
                out = rigid
                for x in phases[min(k*block, start):]:
                    out &= x
                return out
            seen[v] = j
            for _ in range(block):
                phases.append(types(v))
                v = act(a, v)
            v = types(v)
        return 0

    @cache
    def types(v):
        if type(v) is int:
            return v
        if v == m:
            # At an arrow A -> B, iteration is safe if
            # repeated application establishes the target on the entire tail.
            x = 2
            for i, (a, b) in enumerate(arrows[2:], 2):
                if (b == top and repeat(up[a], rigid)) or (b >= 2 and repeat(up[a], up[arrows[b][0]]) >> arrows[b][1] & 1):
                    x |= 1 << i
            return x
        x = 0
        for i, (a, b) in enumerate(arrows[2:], 2):
            if types(act(v, up[a])) >> b & 1:
                x |= up[i]
        return x

    try:
        v = run(t[0], (m,))
        for _ in range(64):
            if type(v) is int or v == m:
                return bool(v)
            v = act(v, rigid)
        return False
    except (Limit, RecursionError):
        return False
    finally:
        types.cache_clear()
        act.cache_clear()
        run.cache_clear()
        repeat.cache_clear()


def ranked(t):
    """Bare iterator with neutral seed. Indices 0 and 1 are operand and old level."""
    if not lam(t):
        return
    step = t[0]
    lifted = 0
    while lam(step):
        lifted += 1
        step = step[0]
    if not app(step) or step[0] != lifted:
        return
    while app(step) and step[0] == lifted:
        step = step[1]
    if not (lam(step) and lam(step[0])):
        return
    e = step[0][0]

    def tree(u):
        return u in (0, 1) or app(u) and tree(u[0]) and tree(u[1])

    def has(u, x):
        return u == x or app(u) and (has(u[0], x) or has(u[1], x))

    if not tree(e) or not has(e, 1) or not has(e, 0):
        return
    if not has(e, (0, 0)):
        return "descending-pairs"
    if has(e, (1, 1)):
        return "collision"


def exposed(t):
    """Two copies at different stages, even inside a positive iteration."""
    if not lam(t):
        return False
    s = t[0]
    if not app(s) or s[0] != 0:
        return False
    while app(s) and s[0] == 0:
        s = s[1]
    if not lam(s):
        return False
    u = s[0]
    while app(u) and u[0] == 1:
        u = u[1]
    if not lam(u):
        return False

    def used(z):
        return isinstance(z, int) or (lam(z) and 0 in free(z[0]) and used(z[0])) or (
            app(z) and used(z[0]) and used(z[1]))

    def pair(z, j):
        if type(z) is int:
            return False
        return z == (j, j) or any(pair(y, j + lam(z)) for y in z)

    return used(u) and pair(u[0], 0) and pair(u[0], 1)


def reset_stack(t):
    """Recognize the two placements of the clock in note 669a."""
    if not lam(t):
        return False

    def peel(u, clock):
        if not app(u) or u[0] != clock:
            return None
        while app(u) and u[0] == clock:
            u = u[1]
        return u

    step = peel(t[0], 0)
    if step is None or not lam(step) or not lam(step[0]):
        return False
    body = step[0][0]
    call = (2, (0, 1))  # a (c b)
    if lam(body):
        return peel(body[0], 3) == call
    return peel(body, 2) == (call,)


def rule(t):
    if (r := ranked(t)):
        return r
    if exposed(t):
        return "collision"
    if reset_stack(t):
        return "stack-reset"
    if prove(t):
        return "arrows-small"
    if prove(t, 4, 125000):
        return "arrows-large"
