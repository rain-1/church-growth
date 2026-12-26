"""Literal Church output by descending stacks and block actions. Notes 188–190.

prove(t) returns ("yes" or "no", rule) for closed syntax t, or None.
Each rule names a derivation. No verdict is inferred from a failed search.
"""
from functools import cache

from atlas import numeral
from blocks_bound import descending, named
from last_loss import contract, literal
from proof37 import homogeneous
from symbolic import app, lam
from tier35 import reduce_pass, simplify


R = named(r"\a\b.b a")
UPDATES = {
    named(r"\a\b.a (\c.c b) b"): "descending-stack",
    named(r"\a\b.b (a (\c.c b))"): "descending-stack-out",
}

# The five old positive tail lemmas get separate prefix checks here.
YES = {
    named(r"\n.n (\b\c.c b c) n D n"): "right-duplicate",
    named(r"\n.n (\b.b (\c\d.d (c d))) n n n"): "commuting",
    named(r"D (\a\b.a (a (b a) Z))"): "boolean-argument",
    named(r"D (\a\b.a (b a a Z))"): "zero-orbit",
    named(r"D (\a\b.a (a b a) Z)"): "boolean-operator",
    named(r"D (\a\b.a b a (\c.b) I)"): "six-columns",
    named(r"D (\a\b.a (\c.b) a I b)"): "triples",
}
TWO_CLOCKS = named(r"D (\a\b.a b (b (a b a)))")
NO = {
    named(r"\n.n (\b\c.c b (\d.d c)) (\b.n) n"): "growing-append",
    named(r"\n.n (\b.b (b (\c\d.d c) b) n) n"): "reversal-inside",
    named(r"\n.n (n (\b.b (\c\d.d c) b n)) n"): "reversal-three",
    named(r"\n.n (n (\b.b (\c\d.d c) n) n) n"): "reversal-restart-power",
    named(r"\n.n (\b.b (\c\d.d c) n) n n n"): "reversal-restart-twice",
}
FAILURE = {
    "growing-append": 3,
    "reversal-inside": 3,
    "reversal-three": 3,
    "reversal-restart-power": 5,
    "reversal-restart-twice": 5,
    "reversal-restart": 3,
    "rigid-height": 7,
}


def prefix(f):
    for n in (0, 1):
        t = f, numeral(n)
        for _ in range(500):
            v = contract(t)
            if v is None:
                if not literal(t):
                    return False
                break
            t = v
        else:
            return False
    return True


def stack(f):
    """Tree clock and arbitrary numeral trees in a constant seed and at exit."""
    if not (lam(f) and app(f[0]) and homogeneous(f[0][1])):
        return
    u = f[0][0]
    if not (app(u) and lam(u[1]) and homogeneous(u[1][0], 1)):
        return
    h = u[0]
    while app(h) and homogeneous(h[0]):
        h = h[1]
    if h != u[0]:
        return UPDATES.get(h)


def restart(f):
    """Any product of tree clocks in the certified interval at input three."""
    if not (lam(f) and app(f[0]) and f[0][1] == numeral(0)):
        return False

    def clock(t):
        if t == 0:
            return 3
        if not app(t):
            raise ValueError
        a, b = map(clock, t)
        return min(60, b**a)

    h, k = f[0][0], 1
    while app(h):
        try:
            k *= clock(h[0])
        except ValueError:
            return False
        if k >= 60:
            return False
        h = h[1]
    return k >= 5 and h == (((0, R), 1),)


class Outside(Exception):
    pass


def trace(f):
    """Fixed input 7. A no result needs positive final height and a rigid body.

    Shape T (H (lambda a b. E) S) Y, with T and H the input itself,
    arbitrary numeral trees S and Y, and E an application tree in a,b,n.
    A trace is returned for either outcome of the depth calculation.
    """
    if not (lam(f) and app(f[0]) and app(f[0][0]) and f[0][0][0] == 0):
        return
    tower, final = f[0][0][1], f[0][1]
    if not (app(tower) and app(tower[0]) and tower[0][0] == 0):
        return
    op, seed = tower[0][1], tower[1]
    if not (lam(op) and lam(op[0]) and homogeneous(seed) and homogeneous(final)):
        return
    body = op[0][0]
    head = body
    while app(head):
        head = head[0]
    if head != 0 or not app(body) or not descending(body):
        return

    # k < 60 is exact. 60+r denotes all k >= 60 congruent to r.
    def pack(k):
        return k if k < 60 else 60 + k % 60

    def evaluate(t, env):
        if type(t) == int and t < len(env):
            return env[t]
        if app(t):
            return act(evaluate(t[0], env), evaluate(t[1], env))
        raise Outside

    @cache
    def act(a, b):
        i, k = a
        if i == 0:
            j, p = b
            return j, pack(p * k if j else p**k)
        previous = (i-1, 1) if i > 1 else initial
        seen = {}
        trail = []
        for step in range(121):
            if k < 60 and step == k:
                return b
            if b in seen:
                start = seen[b]
                period = step - start
                if k >= 60 and (start > 60 or 60 % period):
                    raise Outside
                return trail[start + (k-start) % period]
            seen[b] = step
            trail.append(b)
            b = evaluate(body, (b, previous, m))
        raise Outside

    m = (0, 7)
    try:
        initial = evaluate(seed, (m,))
        t = evaluate(final, (m,))
        path = [t]
        for _ in range(7):
            t = act((7, 1), t)
            path.append(t)
        return path
    except (Outside, RecursionError):
        return None
    finally:
        act.cache_clear()


def prove(t):
    """Check original syntax first, then a bounded forward beta simplification."""
    for f in (t, reduce_pass(t), simplify(t)):
        if f == TWO_CLOCKS:
            return "yes", "two-clocks"
        if f in NO:
            return "no", NO[f]
        if restart(f):
            return "no", "reversal-restart"
        rule = YES.get(f) or stack(f)
        if rule and prefix(f):
            return "yes", rule
        path = trace(f)
        if path and path[-1][0] > 0:
            return "no", "rigid-height"
    return None
