"""Application tables for towers built from argument-linear closures. Note 109."""

from functools import lru_cache

from proof37 import homogeneous
from symbolic import I, app, free, lam, replace

N = "N"
ID = "I"
OLD = "X"
ARG = "b"
F = "f"
FP = "p"


class Outside(Exception):
    pass


def parse(t, env):
    if type(t) == int:
        return env[t]
    if t == I:
        return ID
    if app(t):
        return ("a", parse(t[0], env), parse(t[1], env))
    if not free(t[0]):
        return ("k", parse(replace(t[0], I), env))
    if ARG in env:
        raise Outside
    body = parse(t[0], (ARG,) + env)

    def copies(tree):
        if type(tree) == str:
            return int(tree == ARG)
        return sum(map(copies, tree[1:]))

    if copies(body) > 1:
        raise Outside
    return ("l", body)


def factor(t):
    if not app(t):
        return
    op, seed = t
    counts = []
    while app(op) and homogeneous(op[0]):
        counts.append(op[0])
        op = op[1]
    if counts and lam(op):
        return counts, op[0], seed


def split(t):
    if not app(t):
        return
    if v := factor(t):
        yield v, OLD
    for v, y in split(t[0]):
        try:
            yield v, ("a", y, parse(t[1], (N,)))
        except Outside:
            pass
    if homogeneous(t[0]):
        for v, y in split(t[1]):
            yield v, ("a", N, y)


def height(counts, n, cut, mod):
    # All caps >=4, mod divides four. Every non-leaf homogeneous
    # index is >=4 and is 0,n mod 4 for even,odd n respectively.
    assert n >= 2 and cut >= 4 and mod in (1, 2, 4)

    def pack(v):
        return v if v < cut else cut + (v - cut) % mod

    def val(t):
        if t == 0:
            return pack(n)
        a, b = map(val, t)
        if b < cut and a < cut and b**a < cut:
            return b**a
        return cut + ((n if n % 2 else 0) - cut) % mod

    x = 1
    for t in counts:
        x = pack(x * val(t))
    return x


class Model:
    def __init__(self, body, seed, odd, cut, period, wrap):
        assert wrap >= 2 and odd in (0, 1)
        self.body = body
        self.odd = odd
        self.cut = cut
        self.period = period
        self.wrap = wrap
        self.edges = {}
        self.states = {i: set() for i in range(cut + period)}
        self.states[0] = self.run(seed, 0)
        self.changed = False

    def add(self, dst, src):
        if not dst.issuperset(src):
            dst.update(src)
            self.changed = True
            if len(dst) > 48:
                raise Outside

    def preds(self, i):
        if i == self.cut:
            return i - 1, i + self.period - 1
        return (i - 1,)

    def push(self, y):
        if y[0] == "k":
            return ("k", min(self.wrap, y[1] + 1), y[2])
        return ("k", 1, y)

    def call(self, x, y):
        if x == N:
            if y == F:
                return {FP}
            if y[0] == "t":
                return {("t", y[1], y[2], True)}
            return {y}
        if x == ID:
            return {y}
        if x in (F, FP):
            return {F}
        if x[0] == "k":
            _, d, g = x
            out = {g if d == 1 else ("k", d - 1, g)}
            if d == self.wrap:
                out.add(x)
            return out
        if (x, y) not in self.edges:
            self.edges[x, y] = set()
            self.changed = True
            if len(self.edges) > 1200:
                raise Outside
        return self.edges[x, y]

    def act(self, a, b):
        return {z for x in a for y in b for z in self.call(x, y)}

    def run(self, t, i, arg=None):
        if t == OLD:
            if not i:
                return self.states[0]
            return set().union(*(self.states[p] for p in self.preds(i)))
        if t == ARG:
            return {arg}
        if type(t) == str:
            return {t}
        if t[0] == "a":
            return self.act(self.run(t[1], i, arg), self.run(t[2], i, arg))
        if t[0] == "k":
            return {self.push(y) for y in self.run(t[1], i, arg)}
        if not i:
            raise Outside
        return {("t", i, t[1], False)}

    def expand(self, x, y, dst):
        _, i, b, p = x
        if not p:
            self.add(dst, self.run(b, i, y))
            return
        op = ("t", i, b, False)
        v = {y}
        for _ in range(2 + self.odd):
            v = self.act({op}, v)
        self.add(dst, v)
        self.add(dst, self.act({op}, self.act({op}, dst)))

    def finish(self, t, level):
        if t == OLD:
            return self.states[level]
        if type(t) == str:
            return {t}
        if t[0] == "k":
            return {self.push(y) for y in self.finish(t[1], level)}
        if t[0] == "a":
            return self.act(self.finish(t[1], level), self.finish(t[2], level))
        raise Outside

    def solve(self, finish, tags):
        for _ in range(500):
            self.changed = False
            for i in range(1, len(self.states)):
                self.add(self.states[i], self.run(self.body, i))
            for (x, y), dst in list(self.edges.items()):
                self.expand(x, y, dst)
            out = {}
            for i in tags:
                v = self.finish(finish, i)
                h = self.act(v, {F})
                out[i] = "+" if v and v <= {N, ("k", 1, ID)} else "-" if h == {F} else "?"
            if not self.changed:
                return out
        raise Outside


@lru_cache(maxsize=256)
def solve(body, seed, finish, odd, cut, period, wrap, tags):
    try:
        return Model(body, seed, odd, cut, period, wrap).solve(finish, tags)
    except Outside:
        return {}


def decide(f, parts=((4, 1, 2), (4, 2, 2), (7, 4, 3))):
    if not lam(f):
        return
    for j, ((counts, b, s), finish) in enumerate(split(f[0])):
        try:
            seed = parse(s, (N,))
            body = parse(b, (OLD, N))
        except Outside:
            continue
        for c, d, w in parts:
            yes = True
            for odd in (0, 1):
                levels = {n: height(counts, n, c, d) for n in range(2 + odd, c + 4, 2)}
                out = solve(body, seed, finish, odd, c, d, w, tuple(sorted(set(levels.values()))))
                for n, i in levels.items():
                    if out.get(i) == "-":
                        return "no", n, (j, c, d, w)
                    if out.get(i) != "+":
                        yes = False
            if yes:
                return "yes", 2, (j, c, d, w)
