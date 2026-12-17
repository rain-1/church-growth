"""Finite words of power, neutral, constant and right-application operations."""
from families import app, lam
from positive import free, literal

N, W, MAP = "positive", "value", "endomorphism"


def num(t, env):
    if isinstance(t, int):
        return env[t] == N
    return literal(t) or (app(t) and all(num(x, env) for x in t))


def linear(t, env):
    # Abstract the variable at index 0 as a composition of operations.
    if t == 0:
        return True
    if 0 not in free(t):
        return word(t, env)
    if app(t):
        f, x = t
        if 0 not in free(f):
            return word(f, env) and linear(x, env)
        if 0 not in free(x):
            return word(x, env) and linear(f, env)
    return False


def word(t, env, projections=False):
    if isinstance(t, int):
        return env[t] != MAP
    if literal(t):
        return True
    if lam(t):
        if not projections:
            return linear(t[0], (W,) + env)
        body = t[0]
        k = 0
        while lam(body):
            k += 1
            body = body[0]
        if body == k:
            return True
        if 0 not in free(t[0]):
            return word(t[0], (W,) + env, True)
        # λy.X (K y) with X a projection-algebra value independent of y.
        a = t[0]
        return (app(a) and a[1] == (1,) and 0 not in free(a[0])
                and word(a[0], (W,) + env, True))
    a, b = t
    if not word(b, env, projections):
        return False
    if isinstance(a, int) and env[a] == MAP:
        return True
    if lam(a) and word(a[0], (W,) + env, projections):
        return True
    if app(a) and num(a[0], env) and lam(a[1]):
        if word(a[1][0], (W,) + env, projections):
            return True
    return word(a, env, projections)


def contract_var(t, index, depth=0):
    """Substitute an outer variable for a binder, preserving inner binders."""
    if isinstance(t, int):
        return index + depth if t == depth else t - (t > depth)
    return tuple(contract_var(c, index, depth + lam(t)) for c in t)


def simplify(t):
    if isinstance(t, int):
        return t
    if lam(t):
        return (simplify(t[0]),)
    a, b = map(simplify, t)
    if lam(a) and isinstance(b, int):
        return contract_var(a[0], b)
    return a, b


def recognize(t, env):
    if word(t, env):
        return "word"
    if env == (N,) and word(t, env, True):
        return "projection-algebra"
    if app(t) and num(t[0], env) and lam(t[1]):
        body = t[1][0]
        if word(body, (W,) + env):
            return "word-map"
        if lam(body) and word(body[0], (W, MAP) + env):
            return "map-lift"
    if app(t) and app(t[0]) and num(t[0][0], env) and word(t[1], env):
        step = t[0][1]
        if lam(step) and lam(step[0]) and word(step[0][0], (W, MAP) + env):
            return "seeded-map"
    if lam(t):
        return recognize(t[0], (W,) + env)


def prove(f):
    if free(f):
        raise ValueError("closed term expected")
    if not lam(f):
        return
    rule = recognize(f[0], (N,))
    if not rule and (u := simplify(f[0])) != f[0]:
        rule = recognize(u, (N,))
    if rule:
        return dict(policy="words", rule=rule, judgments=1)
