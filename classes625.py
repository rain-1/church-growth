"""A marked constructor, its powers and two ways to iterate a map. Report 625."""
from blocks_bound import named
from odd37 import numeral
from symbolic import app, lam

R = named(r"\a\b.b a")
V = named(r"\a\b.a b b")
J = named(r"\a\b.b b")
PAD = named(r"\a\b\c\d.d c")
START = named(r"\a\b.a (\c\d.d c)")
STEP = named(r"\m\a.m a m")[0]
PRE = named(r"\m\a.m (a m)")[0]
READ = named(r"\m\a.a m")[0]
# Single applications of the map are written with all binders in place.
DOUBLE = named(r"\a\b.a (a (\c.c b))")
MANY = named(r"\m\a.m (\b.a (\c.c b))")[0]
DUP = named("D")


def ctor(f):
    """H a b with static a,m and incoming b. A top argument needs static left."""
    if not (lam(f) and lam(f[0])):
        return False

    def mark(t):
        if type(t) is int:
            if t not in (0, 1, 3):  # H cannot capture the changing state x
                raise ValueError
            return 2 if t == 0 else 0
        if not app(t):
            raise ValueError
        l, r = map(mark, t)
        if r == 2:
            if l:
                raise ValueError
            return 2
        return int(bool(l or r))

    try:
        return mark(f[0][0]) == 1
    except ValueError:
        return False


def safe(step, h):
    """x can be data or a waiting power of the single constructor h."""
    def extended(t):
        if t == 0 or t == h:
            return True
        if t == 1:
            return False
        if not app(t):
            raise ValueError
        l, r = map(extended, t)
        if l and r:
            raise ValueError
        return r  # E D and D D give D. D E gives E.

    try:
        extended(step)
        return True
    except ValueError:
        return False


def constructors(t):
    if lam(t) and ctor(t):
        yield t
    if app(t):
        yield from constructors(t[0])
        yield from constructors(t[1])


def unary(t):
    """H a b given a: N->N and b,m:N, check body:N."""
    if not (lam(t) and lam(t[0])):
        return False

    def ok(v):
        if type(v) is int:
            return v in (0, 2)
        return app(v) and (v[0] == 1 or ok(v[0])) and ok(v[1])
    return ok(t[0][0])


def clock(t):
    if not (app(t) and numeral(t[0])):
        return
    while app(t) and numeral(t[0]):
        t = t[1]
    return t


def classify(t):
    if not lam(t):
        return
    body = t[0]
    if clock(body) in (DOUBLE, MANY):
        return "map-probe"
    if not app(body):
        return
    top, seed = body
    op = clock(top)
    if op is not None:
        if op == STEP and unary(seed):
            return "numerical-map"
        if (op in (STEP, PRE) and seed == PAD) or (op == READ and seed == START):
            return "start"
        if numeral(seed) and lam(op):
            if any(safe(op[0], h) for h in constructors(op[0])):
                return "constructor"
        if numeral(seed) and app(op) and op[0] in (DUP, op[1]):
            h = op[1]
            # H is under just m, not under m,x.
            if h == named(r"\m\a\b.b m a")[0] or h == named(r"\m\a\b.b (b m a)")[0]:
                return "self"
    if numeral(seed) and app(top) and top[1] in (V, J) and clock(top[0]) == V:
        return "spine"


def prove(t):
    if classify(t):
        return "below-L"
