"""Height of hereditary words via the paths of an expanded proof. See 675."""
from collections import Counter
import csv
import gzip

import blc
from families import app, lam
from partial29 import display
import positive
import contracts667
import words665
import words674
from blocks_bound import named
import size652
import words
from words import W, N, MAP


class Unknown(Exception):
    pass


def clock(u, env):
    if isinstance(u, int) and env[u] == N:
        return 1
    if positive.literal(u):
        return 0
    raise Unknown


def pure(t):
    return isinstance(t, int) or app(t) and pure(t[0]) and pure(t[1])


def path(t, env):
    """Polynomial degree in n, upper bound on prior-map calls along a path."""
    if isinstance(t, int) or positive.literal(t):
        return 0, 0
    if lam(t):
        return path(t[0], (W,) + env)
    a, b = t
    arg = path(b, env)
    if isinstance(a, int) and env[a] == MAP:
        return arg[0], arg[1]+1
    if app(a) and words.num(a[0], env) and lam(a[1]) and words.word(a[1][0], (W,) + env):
        d, calls = path(a[1][0], (W,) + env)
        if calls:
            raise Unknown
        if pure(a[1][0]):
            return arg  # application alone cannot raise word height
        return max(clock(a[0], env) + d, arg[0]), arg[1]
    f = path(a, env)
    return max(f[0], arg[0]), f[1]+arg[1]


def degree(t):
    if not lam(t):
        return
    u, env = t[0], (N,)
    if not words.recognize(u, env):
        u = words.simplify(u)
    rule = words.recognize(u, env)
    if rule not in ("word", "word-map", "seeded-map", "map-lift"):
        return
    while lam(u) and not words.word(u, env):
        env = (W,) + env
        u = u[0]
    try:
        if rule == "word":
            return path(u, env)[0]
        if rule == "word-map":
            return clock(u[0], env) + path(u[1][0], (W,) + env)[0]
        seed = 0
        if rule == "seeded-map":
            seed = path(u[1], env)[0]
            u = u[0]
        d, calls = path(u[1][0][0], (W, MAP) + env)
        if calls <= 1:
            return max(seed, clock(u[0], env) + d)
    except Unknown:
        return


def scan():
    counts = Counter()
    with gzip.open(size652.DATA / 'programs.csv.gz', 'rt') as s:
        for r in csv.DictReader(s):
            b = r["program"]
            n = len(b)
            if n not in (31, 32) or r["law"] or r["domain"] == "finite":
                continue
            k, method, u = size652.classify(b)
            if k != "omega-twice":
                continue
            counts[n] += 1
            yield n, counts[n], b, method, u
    assert counts == {31: 132, 32: 210}


SPECIAL = {
    named(r"\m.m (m m (\a.a (\b\c.a)) m)"): "two-wrappers",
    named(r"\m.m m (\a\b.b (a (\c.c b)))"): "neutral-tower",
    named(r"\m.m m (\a.a (\b.b a)) (\a.m)"): "list",
    named(r"\m.m (\a.a (m K a)) m"): "peel",
}


def classify(t):
    if positive.free(t):
        return
    if (d := degree(t)) is not None and d <= 1:
        return "path", "linear-row"
    if words665.rule(t):
        return "slope", "linear-row"
    if (j := words674.rule(t)):
        return f"orbit-{j}", "primitive"
    if (r := SPECIAL.get(t)):
        return r, "primitive"
    if (r := contracts667.rule(t)) and r != "collision":
        return r, "primitive"


def capped(rows):
    for n, i, b, method, u in rows:
        result = classify(u)
        if not result:
            raise ValueError((n, i, b, display(u)))
        yield n, i, b, method, blc.encode(u), display(u), *result
