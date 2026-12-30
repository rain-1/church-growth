"""Demand propagation for the strip theorems (reports 298, 303, 512)."""
from functools import lru_cache

from symbolic import app, free, lam, num, numeric, replace, small, I
from negative42 import free as open_term


BOT = numeric("no-head")
N = numeric("n")
LIMIT = 16


class Stop(Exception):
    pass


def number(t):
    return num(t) and t[1] == "n"


def height(t):
    """Lower bound for an exact height expression. Literals stay exact."""
    if type(t) is int:
        return t
    if t == "n":
        return LIMIT
    op, a, b = t
    if op == "+":
        return min(100, height(a) + height(b))
    if op == "*":
        return min(100, height(a) * height(b))
    assert op == "^"
    # Both inputs to exponentiation are indices at least LIMIT.
    return 100


def add(i, j):
    if i == 0:
        return j
    if type(i) is int and type(j) is int:
        return i + j
    return "+", i, j


def index(k):
    return k[2] if k[2] is not None else "n"


def numeral(expr):
    return "n", "n", expr


def w(m, i):
    return "n", "W", (m, i)


def tower(t):
    return num(t) and t[1] == "W"


def far(i, j):
    """Sufficient condition for i >= j + 6."""
    if type(j) is int and height(i) >= j + 6:
        return True
    if type(i) is tuple and i[0] == "+":
        return ((i[1] == j and height(i[2]) >= 6) or
                (i[2] == j and height(i[1]) >= 6))
    return False


def pair(f, x):
    m, i = f[2]
    u, j = x[2]
    if m != u:
        return
    if i == 0:
        return w(m, add(j, 1))
    if j == 0:
        if i == 1:
            # W_1 T = T M T = M M M.
            k = index(m)
            return numeral(("^", k, ("^", k, k)))
        return BOT if height(i) >= 6 else None
    if j == 1:
        # W_i W_1 = W_(q+i-1). Here we only need exact literal i.
        if type(i) is int:
            return w(m, add(i-1, ("^", index(m), index(m))))
        return
    if i == 1:
        return BOT if height(j) >= 7 else None
    if i == j or far(i, j) or far(j, i) or i == 2:
        return BOT


def strip(b, fuel=600):
    """Return a symbolic reduct at n >= 16. BOT guarantees no head NF."""
    @lru_cache(maxsize=1024)
    def norm(t, depth):
        nonlocal fuel
        fuel -= 1
        if fuel < 0 or not small(t, 125):
            raise Stop
        if lam(t):
            body = norm(t[0], depth)
            if body == BOT:
                return BOT
            if (app(body) and app(body[0]) and body[0][0] == 0 and
                    tower(body[1]) and body[0][1] == body[1][2][0]):
                m, i = body[1][2]
                return w(m, add(i, 1))
            if lam(body):
                v = body[0]
                if (app(v) and v[1] == 1 and app(v[0]) and
                        v[0][0] == 0 and number(v[0][1])):
                    return w(v[0][1], 0)
            return (body,)
        if not app(t):
            return t
        f = norm(t[0], depth)
        if f == BOT:
            return BOT
        x = norm(t[1], depth)
        if lam(f):
            return norm(replace(f[0], x), depth)
        if number(f):
            if x == BOT:
                return BOT
            if number(x):
                return numeral(("^", index(x), index(f)))
            if app(x) and number(x[0]):
                return norm((numeral(("*", index(f), index(x[0]))), x[1]), depth)
            if lam(x) and not free(x[0]):
                return x
            if x == I:
                return I
        if tower(f):
            m, i = f[2]
            if i != 0 and x == BOT:
                return BOT
            if tower(x):
                z = pair(f, x)
                if z is not None:
                    return z
            if i == 0:
                # T x is an appender, not strict in x.
                return (((0, m), replace(x, None, 0, 1)),)
            if type(i) is int:
                return norm(((x, m), w(m, i-1)), depth)
        if app(f) and number(f[0]):
            count, step = f
            if tower(step):
                m, i = step[2]
                if height(i) >= 4 and x == m:
                    return BOT
                if i == 0 and tower(x) and x[2][0] == m:
                    return w(m, add(x[2][1], index(count)))
            if depth:
                strict = norm((step, BOT), depth-1) == BOT
                if strict:
                    y = x
                    for _ in range(8):
                        y = norm((step, y), depth-1)
                        if y == BOT:
                            return BOT
        return f, x

    try:
        return norm((b, N), 4)
    finally:
        norm.cache_clear()


def prove(b):
    if open_term(b):
        raise ValueError("expected closed program")
    try:
        if strip(b) == BOT:
            return "strip"
    except (Stop, RecursionError):
        return None
