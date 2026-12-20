"""Finite action on test arguments. See note 129."""

from functools import cache

from induct41 import bounded, substitute, towers
from symbolic import I, K, app, free, lam

ID, BUILD, TOP, STATE, N = "I", "K", "?", "X", "N"


def const(x):
    return "c", x


ZERO = const(ID)


class Outside(Exception):
    pass


class Action:
    def __init__(self, n, k, mod, depth):
        assert k >= 2 and n >= k and mod in (2, 6, 12)
        self.k, self.mod = k, mod
        self.num = N, n % mod
        self.domain = []
        # All generated numerical indices have the input parity.
        for x in [ID, *((N, j) for j in range(n % 2, mod, 2))]:
            for _ in range(depth + 1):
                self.domain.append(x)
                x = const(x)
        self.valid = set(self.domain)
        self.fuel = 5000
        self.row = {}
        self.memo = cache(self.apply)

    def run(self, t, env):
        if type(t) == int:
            return env[t]
        if t == I:
            return ID
        if t == K:
            return BUILD
        if app(t):
            return self.call(self.run(t[0], env), self.run(t[1], env))
        if not free(t[0]):
            return const(self.run(t[0], (TOP,) + env))
        return "l", t[0], tuple(x if free(t, i) else TOP for i, x in enumerate(env))

    def call(self, g, x):
        self.fuel -= 1
        if self.fuel < 0 or not bounded((g, x)):
            raise Outside
        return self.memo(g, x)

    def apply(self, g, x):
        if g == STATE:
            return self.row.get(x, TOP)
        if g == TOP:
            return TOP
        if g == ID:
            return x
        if g == BUILD:
            return const(x)
        if g[0] == "c":
            return g[1]
        if g[0] == "l":
            return self.run(g[1], (x,) + g[2])
        if g[0] == N:
            if x == ID or x[0] == "c":
                return x
            if x[0] == N:
                return N, pow(x[1], g[1] + self.mod, self.mod)
            if x[0] == "p":
                return "p", x[1], (x[2] * g[1]) % self.mod
            return "p", x, g[1]
        _, op, r = g
        path = []
        for i in range(self.k + self.mod + 1):
            if x in path:
                j = path.index(x)
                p = i - j
                if j <= self.k and self.mod % p == 0:
                    return path[j + (r - j) % p]
                break
            path.append(x)
            x = self.call(op, x)
        return TOP

    def observe(self, g):
        if g in self.valid:
            return g
        out = []
        for b in self.domain:
            y = self.call(g, b)
            out.append(y if y in self.valid else TOP)
        return "row", tuple(out)

    def load(self, obs):
        self.memo.cache_clear()
        if obs[0] != "row":
            self.row = {}
            return obs
        self.row = dict(zip(self.domain, obs[1], strict=True))
        return STATE

    def answer(self, f, tower, trace=None):
        target, d, op, seed = tower
        if d:
            raise Outside
        t = target[0]
        height = 1
        while t != op:
            h = self.run(t[0], (self.num,))
            if h[0] != N:
                raise Outside
            height = height * h[1] % self.mod
            t = t[1]
        body = substitute(f[0], target, 0)
        step = self.run(op, (self.num,))
        obs = self.observe(self.run(seed, (self.num,)))
        path = []
        while obs not in path:
            if len(path) >= self.k + self.mod:
                raise Outside
            path.append(obs)
            obs = self.observe(self.call(step, self.load(obs)))
        j = path.index(obs)
        period = len(path) - j
        if trace is not None:
            trace.extend([path, j])
        if j > self.k or self.mod % period:
            raise Outside
        x = self.load(path[j + (height - j) % period])
        out = self.run(body, (self.num, x))
        return out == ZERO or out[0] == N


def proof(f, tower, k, mod, depth):
    for n in range(k, k + mod):
        m = Action(n, k, mod, depth)
        try:
            if not m.answer(f, tower):
                return False
        except (Outside, RecursionError):
            return False
        finally:
            m.memo.cache_clear()
    return True


def decide(f):
    if lam(f):
        for j, t in enumerate(towers(f[0])):
            if not t[1]:
                for k, mod, depth in ((4, 2, 3), (6, 6, 3), (8, 12, 4)):
                    if proof(f, t, k, mod, depth):
                        return k, (j, mod, depth)
