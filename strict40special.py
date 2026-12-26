"""Marked application tables and small families of strict laws. Notes 191–194 and 207."""
from functools import lru_cache

import numerals
import stages41 as st
from blocks_bound import LEMMAS, descending, named
from proof37 import homogeneous
from symbolic import D, I, app, lam

# These rules prove literal output on n>=2, including both directions of
# precomposition. Never inherit a new growth-only label automatically.
PROVED_TAILS = frozenset("""
    erase-I successor-left successor-right double-constant oracle-word triangular
    ignored-square ignored-iterate ignored-return ignored-power precompose
    constant-builder two-projections moving-right fixed-right
""".split())

SQUARE = named(r"D (\a\b.a b (a (a b) a))")
TWO_SEEDS = named(r"D (\a\b.b I (a b (b a)))")
REVERSAL = named(r"\n.n (\a\b.b (b (\z.z a))) n n n")
PAIR = named(r"\n.n (\a\b.b a a) (\c\d.n) n n")
DOUBLE = named(r"\n.n (\a\b.b (b a)) n n (\c.n) n")
APPEND = named(r"\n.D (\a.a (a (\b\c.c b n)))")
PUSH = named(r"D (\a\b.a (\c.b) a (\c.b) b)")
ETA = named(r"\n.n n (\a.a (\b\c.b a c)) (\a.n)")
ROTATE = named(r"\n.n n (\a\b.b a (\c.b)) n n n")
SIX = named(r"D (\a\b.b (b b) a b (\c.b))")

TURN = named(r"\n.D (\a.a (\b\c.a c b) n)")

BASE = ("k", ("k", st.N))


def compile_body(body, seed):
    """Use only the grammar with the strict height drop of note 170."""
    if not descending(body):
        raise st.Outside

    def visit(t):
        if type(t) is int:
            if t not in (0, 1, 2):
                raise st.Outside
            return (st.B, ("prev", seed), st.N)[t]
        if t == I:
            return st.ID
        if app(t):
            return "a", visit(t[0]), visit(t[1])
        if t == ((0, 2),):  # R applied to the previous level
            return "l", ("a", st.B, ("prev", seed))
        raise st.Outside

    return visit(body)


def apps(f, *args):
    for x in args:
        f = "a", f, x
    return f


def at(i, seed=st.N):
    return "at", seed, i


class Marked(st.Table):
    """Demand-driven saturation, with two independent seed families."""

    def __init__(self, n, mod, minimum, exact):
        if mod not in (2, 6, 12, 60) or minimum < 2:
            raise st.Outside
        # The inherited scheduler only needs the original moduli to set
        # up the work queue. Use the extra modulus for the 7-input proof.
        super().__init__(n, 12 if mod == 60 else mod, 2, 2, minimum)
        self.n, self.mod = n % mod, mod
        self.exact = exact

    def level(self, seed, height):
        if height == 0:
            return self.run(seed, 0)
        if height < 0:
            raise st.Outside
        if not self.exact and height >= 2:
            height = 2 + height % 2
        return {("l", height, self.step[seed], None)}

    def run(self, t, i, b=None):
        if t == st.N:
            return {(st.N, self.n, "M")}  # distinguish the original input
        if t[0] == "prev":
            v = self.level(t[1], i - 1)
            if not self.exact and i == 2:
                v |= self.level(t[1], 3)
            return v
        if t[0] == "at":
            return self.level(t[1], t[2])
        return super().run(t, i, b)


def solve(body, expr, n, *, mod=2, minimum=2, exact=False, seeds=(st.N,)):
    """With exact=True each explicit stage in expr is literal."""
    steps = {seed: compile_body(body, seed) for seed in seeds}
    return Marked(n, mod, minimum, exact).solve(((), steps, None, expr))


def numerical(values):
    return bool(values) and all(v[0] == st.N for v in values)


def diagonal(t, n):
    body = t[1][0][0]
    q = n*n + n
    if t == SQUARE:
        a, b = at(1), at(q)
        return solve(body, apps(a, apps(b, apps(a, b, a))), n)
    if t == TWO_SEEDS:
        return solve(body, apps(at(n, st.ID), at(q)), n, seeds=(st.N, st.ID))
    raise st.Outside


def tower(t):
    """Read λm.m F m p m, where p is I or m. Check F's grammar later."""
    if not lam(t):
        return
    z = t[0]
    if not (app(z) and z[1] == 0 and app(z[0]) and z[0][1] in (I, 0)):
        return
    y, probe = z[0]
    if not (app(y) and y[1] == 0 and app(y[0]) and y[0][0] == 0):
        return
    f = y[0][1]
    if lam(f) and lam(f[0]):
        return f[0][0], st.ID if probe == I else st.N


def reversal_failure(t):
    if t != REVERSAL:
        return False
    body, probe = tower(t)
    v = solve(body, apps(at(7), probe, st.N), 7, mod=60, minimum=7, exact=True)
    return v == {("l", 6, compile_body(body, st.N), 43)}


def marked_pair():
    """Find the simultaneous fixed observations of the self-pair and M."""
    body = PAIR[0][0][0][0][1][0][0]
    for n in range(2, 11):
        h = min(n, 5)
        x = at(h, BASE)

        def check(expr):
            return solve(body, expr, n, mod=6, minimum=h, exact=True, seeds=(BASE,))

        if n < 5:
            if not numerical(check(apps(x, st.N, st.N))):
                return False
        elif any(check(apps(x, y)) != {(st.N, n % 6, "M")} for y in (x, st.N)):
            return False
    return True


def reversal_rank(t):
    """Match D (λa b.Q(b) a (λz.z b) b) with Q an application tree in b."""
    if not (app(t) and t[0] == D and lam(t[1]) and lam(t[1][0])):
        return False
    body = t[1][0][0]
    return (app(body) and body[1] == 0 and app(body[0]) and body[0][1] == ((0, 1),)
            and app(body[0][0]) and body[0][0][1] == 1
            and bool(homogeneous(body[0][0][0])))


def tail(t):
    if reversal_rank(t):
        return "reversal-rank"
    rule = LEMMAS.get(t)
    if rule in PROVED_TAILS:
        return rule
    if t in (SQUARE, TWO_SEEDS):
        if all(numerical(diagonal(t, n)) for n in (2, 3)):
            return "marked-square" if t == SQUARE else "marked-two-seeds"
    if t == PAIR and marked_pair():
        return "marked-fixed-pair"
    if t == DOUBLE:
        return "even-diagonal"
    if t == APPEND:
        return "alternating-append"
    if t == PUSH:
        return "constant-depth"
    if parts := tower(t):
        body, probe = parts
        if all(numerical(solve(body, apps(at(n), probe, st.N), n)) for n in (2, 3)):
            return "marked-height"


def six_start():
    """Replay two G steps with Y_i z = z^[6] Y_(i-1). Note 207."""
    # 36 represents any positive multiple of 36, 1 and 6 are exact.
    def iterate(step, count, y):
        if count in (1, 6):
            for _ in range(count):
                y = step(y)
            return y
        states = []
        while y not in states:
            if len(states) >= 72:
                raise st.Outside
            states.append(y)
            y = step(y)
        start = states.index(y)
        period = len(states) - start
        if start > 36 or 36 % period:
            raise st.Outside
        return states[start + (36 - start) % period]

    @lru_cache(None)
    def apply(x, y):
        if x in (6, 36):
            if y in (6, 36):
                return 36
            if y[0] == "theta":
                raise st.Outside
            return (*y[:-1], min(36, x * y[-1]))
        if x[0] == "theta":
            return "push", x[1], y, 1
        if x[0] == "Y":
            def step(z):
                return iterate(lambda w: apply(z, w), 6, x[1])
        elif x[0] == "push":
            def step(z):
                return apply(apply(x[1], z), x[2])
        else:
            raise st.Outside
        return iterate(step, x[-1], y)

    y = [6]
    for _ in range(5):
        y.append(("Y", y[-1], 1))
    x = y[5]
    for expected in [("Y", y[2], 36), 36]:
        x = apply(apply(x, ("theta", x)), 6)
        if x != expected:
            return False
    return True


def prove(t):
    """Return a checked strict-numeral verdict or None, never a guess."""
    if t == ETA:
        return "no", "eta-spine-2"
    if t == ROTATE:
        return "no", "rotation-7"
    if t == SIX:
        return "no", "six-rows-3"
    try:
        if t == TURN and six_start():
            return "no", "turn-6"
        if reversal_failure(t):
            return "no", "marked-reversal-7"
        if (rule := tail(t)) and all(numerals.concrete(t, n, 100000) is True for n in (0, 1)):
            return "yes", rule
    except (st.Outside, RecursionError):
        pass
    return None
