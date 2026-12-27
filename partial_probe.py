"""Two universal obstructions to a numerical answer. See note 275."""
from symbolic import app, lam

# Distinct rigid f, words f^k x, other rigid heads, abstractions, unknown.
F, W, B, L, ANY = range(5)


def shape(h, t):
    if h == F:
        return W if t == W else ANY if t == ANY else B
    if h in (W, B):
        return B
    return ANY


def repeat(step, state):
    """Join all outcomes after at least two iterations of the same transformer."""
    state = step(step(state))
    return state if step(state) == state else ANY


def transformer(body, prev, start):
    """Abstract action of S prev on a single operand. prev denotes f or a lambda."""
    def run(e, x):
        if type(e) == int:
            return (x, F if start else L, L)[e]
        if lam(e):
            return L
        a, b = e
        arg = run(b, x)
        if a == 1:
            return prev[arg]
        if a == 2:
            return L
        if a == (2, 1):
            return repeat(prev.__getitem__, arg)
        return shape(run(a, x), arg)
    return tuple(run(body, x) for x in range(5))


def wrong_word(f):
    """M S, with S X y = E or S X = M (λy.E). Try every positive height."""
    if not lam(f) or not app(f[0]) or f[0][0] != 0:
        return False
    s = f[0][1]
    if not lam(s):
        return False
    inner = s[0]
    power = app(inner) and inner[0] == 1
    if power:
        inner = inner[1]
    if not lam(inner):
        return False
    prev = tuple(shape(F, x) for x in range(5))
    seen = set()
    for i in range(64):
        v = transformer(inner[0], prev, i == 0)
        if power:
            v = tuple(repeat(v.__getitem__, x) for x in range(5))
        if v[W] not in (B, L, F):
            return False
        if v in seen:
            return True
        seen.add(v)
        prev = v
    return False


def superpower(f):
    """M S M. If X z ≥ z, show that S X z ≥ z^z on every z ≥ 2."""
    if not lam(f) or not app(f[0]) or f[0][1] != 0:
        return False
    it = f[0][0]
    if not app(it) or it[0] != 0 or not lam(it[1]) or not lam(it[1][0]):
        return False

    def degree(u):
        # -1 is unsupported. 0,1,2 stand for lower bounds 2,z,z^z.
        if type(u) == int:
            return {0: 1, 2: 0}.get(u, -1)
        if not app(u):
            return -1
        a, b = u
        d = degree(b)
        if a == 1:  # call the old map
            return d
        c = degree(a)
        if min(c, d) < 0:
            return -1
        # Applying C_p to C_q returns q^p.
        if c >= 1 and d >= 1:
            return 2
        return max(c, d)
    return degree(it[1][0][0]) == 2
