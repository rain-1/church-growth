"""Synthesize a conjunction of inductive observations. See note 99."""

from functools import cache
from itertools import product

from arithmetic import D, I, K
from proof37 import homogeneous
from symbolic import app, free, lam

N = "N"
X = "X"
ID = "I"
BUILD = "K"
DUP = "D"
FUN = "f"
END = "z"
WORD = "w"


def const(x):
    return ("c", x)


ZERO = const(ID)


def power(x):
    if x == N or x == ID or x[0] == "c":
        return x
    if x[0] == "p":
        return x
    return ("p", x)


class Limit(Exception):
    pass


def algebra(facts, minimum, parity, abstract=False):
    fuel = 40000

    def reduce(x):
        return facts.get(x, x)

    def run(t, env):
        if type(t) == int:
            return env[t]
        if t == I:
            return ID
        if t == K:
            return BUILD
        if t == D:
            return DUP
        if app(t):
            return act(run(t[0], env), run(t[1], env))
        if not free(t[0]):
            return const(run(t[0], (None,) + env))
        b = t[0]
        if app(b) and b[1] == 0 and not free(b[0]):
            h = run(b[0], (None,) + env)
            if h[0] in ("I", "K", "D", "N", "p", "c", "l") or (abstract and h == X):
                return h
        env = tuple(x if free(t, i) else None for i, x in enumerate(env))
        while env and env[-1] is None:
            env = env[:-1]
        return ("l", b, env)

    def act(g, x):
        nonlocal fuel
        fuel -= 1
        if fuel < 0 or not bounded((g, x)):
            raise Limit
        return memo(g, x)

    @cache
    def memo(g, x):
        if g == ID:
            return x
        if g == N:
            return reduce(power(x))
        if g == BUILD:
            return const(x)
        if g == DUP:
            return act(x, x)
        if g == FUN and x in (END, WORD):
            return WORD
        if g[0] == "c":
            return g[1]
        if g[0] == "l":
            return run(g[1], (x,) + g[2])
        if g[0] == "p":
            v = reduce(("a", g, x))
            if v[0] != "a":
                return v
            if g[1] == FUN and x in (END, WORD):
                return WORD
            values = [x]
            for i in range(1, minimum + 3):
                y = act(g[1], values[-1])
                if i <= minimum + 1 and y == values[-1]:
                    return y
                if parity is not None and i >= 2 and y == values[-2]:
                    return values[-2 + (parity != i % 2)]
                values.append(y)
                if i > minimum and parity is None:
                    break
        return reduce(("a", g, x))

    def eval_expr(t, v):
        if t == X:
            return v
        if t[0] == "l":
            return ("l", t[1], tuple(eval_expr(y, v) if y else None for y in t[2]))
        if t[0] == "a":
            return act(eval_expr(t[1], v), eval_expr(t[2], v))
        if t[0] == "p":
            return reduce(power(eval_expr(t[1], v)))
        if t[0] == "c":
            return const(eval_expr(t[1], v))
        return t

    return run, act, eval_expr, memo.cache_clear


def towers(t, depth=0):
    if app(t):
        op, seed = t
        ns = []
        while app(op) and homogeneous(op[0], depth):
            ns.append(op[0])
            op = op[1]
        if ns and lam(op):
            yield t, depth, op, seed
        yield from towers(t[0], depth)
        yield from towers(t[1], depth)
    elif lam(t) and depth < 2:
        yield from towers(t[0], depth + 1)


def substitute(t, target, depth, j=0):
    # Under the outer input binder, add a new free variable beyond it.
    if j == depth and t == target:
        return j + 1
    if type(t) == int:
        return t
    return tuple(substitute(x, target, depth, j + lam(t)) for x in t)


def fixed(t):
    if type(t) == str:
        return t != X
    return t[0] == "c" and fixed(t[1])


def patterns(extra):
    basic = [N, ID, ZERO, const(N), BUILD, DUP, const(ZERO)]
    basic.extend(x for x in extra if x not in basic)
    for x in (*basic, X, power(X), const(X)):
        yield ("a", X, x)
    for x, y in product([*basic, X, power(X)], repeat=2):
        yield ("a", ("a", X, x), y)
        yield ("a", X, ("a", x, y))
    for x in (*basic, X):
        yield ("a", power(X), x)
        yield ("a", power(X), ("a", X, x))
    for x, y, z in product([N, ID, X], repeat=3):
        yield ("a", ("a", ("a", X, x), y), z)


def accepts(run, act, body, v):
    y = run(body, (N, v))
    if y in (N, ZERO):
        return True
    if y[0] not in ("p", "c", "l", "N", "I", "D", "K"):
        return False
    h = act(y, FUN)
    return h[0] in ("p", "c", "l", "N", "I", "D", "K") and act(h, END) in (END, WORD)


def bounded(t):
    todo = [t]
    for _ in range(90):
        if not todo:
            return True
        x = todo.pop()
        if type(x) == tuple:
            todo.extend(x)
    return False


def check(f, tower, start, minimum, parity):
    target, d, op, seed = tower
    # A target beneath output binders must not depend on them.
    if any(free(target, i) for i in range(d)):
        return False
    body = substitute(f[0], target, d)
    run, act, expand, clear = algebra({}, minimum, parity)
    try:
        env = (None,) * d + (N,)
        v = run(seed, env)
        step = run(op, env)
        for _ in range(start):
            v = act(step, v)
        if not bounded(v):
            return False
        extra = []
        for t in (((0, I),), ((0, 1),), ((1, 0),), ((0, (0, 1)),), ((0, 0),)):
            extra.append(run(t, (N,)))
        for t in (((0, 1),), ((1, (1, 0)),), ((1, 1),), ((1, 0),), ((0, (1, 0)),)):
            extra.append(run(t, (X,)))
        abstract = v[0] in ("I", "K", "D", "N", "p", "c", "l")
        inv = {}
        for pat in patterns(extra):
            try:
                out = expand(pat, v)
                if fixed(out) and bounded(out):
                    inv[pat] = out
            except (Limit, RecursionError):
                pass
    finally:
        clear()

    for _ in range(12):
        if not inv and not abstract:
            return False
        run, act, expand, clear = algebra(inv, minimum, parity, abstract)
        try:
            new = act(step, X)
            if parity is not None:
                new = act(step, new)
            if abstract and new[0] not in ("I", "K", "D", "N", "p", "c", "l") and new != X:
                abstract = False
                continue
            keep = {}
            for pat, value in inv.items():
                try:
                    if expand(pat, new) == value:
                        keep[pat] = value
                except (Limit, RecursionError):
                    pass
            if len(keep) == len(inv):
                return accepts(run, act, body, X)
            inv = keep
        finally:
            clear()
    return False


def decide(f, minimum=2, split=False):
    if not lam(f):
        return
    for i, tower in enumerate(towers(f[0])):
        starts = []
        for parity in (0, 1) if split else (None,):
            for start in range(minimum + 1):
                if parity is not None and start % 2 != parity:
                    continue
                try:
                    if check(f, tower, start, minimum, parity):
                        starts.append(start)
                        break
                except (Limit, RecursionError):
                    pass
            else:
                break
        else:
            return i, *starts
