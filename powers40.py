"""Observations quantified over all positive composition powers. Note 87."""

from functools import cache

from scale import Unknown
from symbolic import D, I, K, app, free

N = ("N",)
ID = ("I",)
BUILD = ("K",)
DUP = ("D",)
ANY = ("any",)
F = ("f",)
WORD = ("word",)
CHAIN = ("chain",)


def wrap(x):
    return "const", x


Z = wrap(ID)
BASIS = (N, ID, Z, wrap(N), wrap(wrap(N)), BUILD, DUP, wrap(Z), F, WORD, CHAIN, ANY)
SAFE = (*BASIS[:-1], wrap(WORD), wrap(F), wrap(CHAIN))


def evaluate(f, lower=2, residue=None, debug=False, deep=False):
    """One input class. With a residue, n is also fixed modulo 12."""
    if lower < 2:
        raise ValueError("the numeral class starts at two")
    fuel = 12000
    probing = 0

    def run(t, env):
        if type(t) == int:
            return env[t]
        if t == I:
            return ID
        if t == D:
            return DUP
        if t == K:
            return BUILD
        if app(t):
            op = run(t[0], env)
            if op[0] == "const":
                return op[1]
            return act(op, run(t[1], env))
        if not free(t[0]):
            return wrap(run(t[0], (None,) + env))
        return "lam", t[0], tuple(v if free(t, i) else None for i, v in enumerate(env))

    def power(x, k):
        # k=(minimum, optional residue mod 12)
        if x == ID or x[0] == "const":
            return x
        if x == N or x[0] == "input":
            return N
        if x in (CHAIN, F):
            return CHAIN
        if x[0] == "pow":
            (a, b), (c, d) = x[1], k
            r = None if b is None or d is None else b * d % 12
            return power(x[2], (min(16, a * c), r))
        return "pow", k, x

    def widen(x):
        if x[0] == "input":
            return N
        if x[0] == "const":
            return wrap(widen(x[1]))
        return x

    def abstraction(x):
        if x[0] in ("partial", "obs"):
            return x[1][-1] is True
        return x[0] not in ("word", "f", "any")

    # The last five probes depend on X or the unknown result of a constant.
    # Row layout is tests(x) followed by the abstraction flag.
    def tests(x):
        p = power(x, (1, None))
        return (*BASIS, x, p, wrap(x), wrap(p), wrap(ANY))

    def observe(x):
        nonlocal probing
        probing += 1
        row = []
        try:
            for a in tests(x):
                try:
                    v = widen(act(x, a))
                    if v in SAFE or v[0] == "partial":
                        row.append(v)
                    elif deep and probing == 1:
                        tab = observe(v)
                        row.append(("partial", tab) if any(tab) else None)
                    else:
                        row.append(None)
                except (Unknown, RecursionError):
                    row.append(None)
            return (*row, abstraction(x))
        finally:
            probing -= 1

    def select(k, j, i):
        p = i - j
        a, b = k
        if a < j:
            raise Unknown
        if p == 1:
            return j
        if b is None or 12 % p:
            raise Unknown
        return j + (b - j) % p

    def loop(k, op, x):
        """Cycle on guarantees. A new name prevents conflating two maps."""
        seen = {}
        for i in range(10):
            row = observe(x)
            if debug:
                print(i, row)
            if not any(row[:-1]):
                raise Unknown
            if row in seen:
                try:
                    result = list(seen)[select(k, seen[row], i)]
                except Unknown:
                    reachable = list(seen)[min(k[0], seen[row]) :]
                    result = tuple(
                        col[0] if all(v == col[0] for v in col) else None for col in zip(*reachable)
                    )
                return "obs", result, object()
            seen[row] = i
            x = act(op, ("obs", row, object()))
        raise Unknown

    def repeat(k, op, x):
        if not probing and op[0] == "lam" and x != ANY:
            try:
                return loop(k, op, x)
            except (Unknown, RecursionError):
                pass
        seen = {}
        for i in range(10):
            if x in seen:
                return list(seen)[select(k, seen[x], i)]
            seen[x] = i
            x = act(op, x)
        raise Unknown

    def act(g, x):
        todo = [g, x]
        for _ in range(600):
            if not todo:
                return memo(g, x) if probing else step(g, x)
            t = todo.pop()
            if type(t) == tuple:
                todo.extend(t)
        raise Unknown

    def step(g, x):
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise Unknown
        if g[0] == "const":
            return g[1]
        if g == ID:
            return x
        if g == BUILD:
            return wrap(x)
        if g == DUP:
            return act(x, x)
        if g in (F, CHAIN) and x == WORD:
            return WORD
        if g[0] == "lam":
            return run(g[1], (x,) + g[2])
        if g[0] == "pow":
            return repeat(g[1], g[2], x)
        if g[0] in ("obs", "partial"):
            choices = tests(g)
            y = widen(x)
            if x[0] == "pow" and x[2] == g:
                y = power(g, (1, None))
            if x[0] == "const" and x[1][0] == "pow" and x[1][2] == g:
                y = wrap(power(g, (1, None)))
            if y in choices and (g[0] == "obs" or y in BASIS):
                v = g[1][choices.index(y)]
                if v:
                    return v
            if y[0] == "const" and (v := g[1][-2]):
                return v
            if v := g[1][BASIS.index(ANY)]:
                return v
            raise Unknown
        if g == N:
            return power(x, (2, None))
        if g[0] == "input":
            return power(x, (lower, residue))
        raise Unknown

    # No fresh names are allocated while probing. Keep other calls uncached.
    memo = cache(step)

    try:
        # Keep the outer clock only if needed. Widen it for probes.
        v = act(run(f, ()), N if residue is None and lower == 2 else ("input",))
        if widen(v) in (N, Z):
            return True
        if not abstraction(v):
            return False
        h = act(v, F)
        return abstraction(h) and act(h, WORD) == WORD
    except (Unknown, RecursionError):
        return False
    finally:
        memo.cache_clear()
