"""Inductive application tables with intermediate stages. See notes 129-131."""

from collections import defaultdict, deque

from levels41 import Outside, factor
from symbolic import I, app, free, lam

N, X, B, ID = "N", "X", "b", "I"


def parse(t, env):
    if type(t) == int:
        if env[t] is None:
            raise Outside
        return env[t]
    if t == I:
        return ID
    if app(t):
        return "a", parse(t[0], env), parse(t[1], env)
    if not free(t[0]):
        return "k", parse(t[0], (None,) + env)
    # A nested definition may capture older states but no outer operand.
    body = parse(t[0], (B,) + tuple(None if x == B else x for x in env))
    linear(body)
    return "l", body


def linear(t):
    if type(t) == str or t[0] == "l":
        return t == B
    if t[0] == "k":
        return linear(t[1])
    a, b = t[1:]
    left, right = linear(a), linear(b)
    if left and right:
        # b^j applied to an independent argument, not b^j b.
        v = t
        while type(v) == tuple and v[0] == "a" and v[1] == B:
            v = v[2]
        if v == t or linear(v):
            raise Outside
    return left or right


def towers(t):
    if not app(t):
        return
    if v := factor(t):
        yield v, X
    for v, f in towers(t[0]):
        yield v, ("a", f, parse(t[1], (N,)))
    for v, f in towers(t[1]):
        yield v, ("a", parse(t[0], (N,)), f)


class Table:
    def __init__(self, n, mod, cut, period, minimum, limit=12000):
        assert mod in (2, 6, 12) and mod % period == 0 and n >= minimum >= cut >= 1
        assert minimum >= 2
        self.n = n % mod
        self.mod = mod
        self.cut = cut
        self.period = period
        self.minimum = minimum
        self.limit = limit
        self.edges = {}
        self.users = defaultdict(set)
        self.todo = deque()
        self.pending = set()

    def schedule(self, key):
        if key not in self.pending:
            self.todo.append(key)
            self.pending.add(key)

    def use(self, key):
        self.users[key].add(self.current)
        if key not in self.edges:
            self.edges[key] = set()
            self.schedule(key)
        return self.edges[key]

    def call(self, x, y):
        if x == ID:
            return (y,)
        if x[0] == "k":
            return (x[1],)
        if x[0] == N:
            if y[0] == N:
                return ((N, pow(y[1], x[1] + self.mod, self.mod)),)
            if y[0] == "l":
                _, i, body, k = y
                count = x[1] if k is None else k * x[1] % self.mod
                return (("l", i, body, count),)
            return (y,)
        return self.use(("edge", x, y))

    def apply(self, a, b):
        return {v for x in a for y in b for v in self.call(x, y)}

    def run(self, t, i, b=None):
        if t == X:
            if i == self.cut:
                return self.use(i - 1) | self.use(i + self.period - 1)
            return self.use(i - 1)
        if t == B:
            return {b}
        if t == ID:
            return {ID}
        if t == N:
            return {(N, self.n)}
        if t[0] == "k":
            out = set()
            for v in self.run(t[1], i, b):
                if v[0] == "k" and v[1][0] == "k" and v[1][1][0] == "k":
                    raise Outside
                out.add(("k", v))
            return out
        if t[0] == "l":
            return {("l", i, t[1], None)}
        return self.apply(self.run(t[1], i, b), self.run(t[2], i, b))

    def expand(self, key):
        if type(key) == int:
            return self.run(self.step if key else self.seed, key)
        if key == "out":
            # Use an extra stage so even a closure in the answer is valid.
            return self.run(self.finish, self.height + 1)
        _, (_, i, body, count), y = key
        if count is None:
            return self.run(body, i, y)
        op = {("l", i, body, None)}
        length = self.minimum + (count - self.minimum) % self.mod
        start = {y}
        for _ in range(length):
            start = self.apply(op, start)
        more = self.edges[key]
        for _ in range(self.mod):
            more = self.apply(op, more)
        return start | more

    def solve(self, shape):
        counts, self.step, self.seed, self.finish = shape

        def value(t):
            if t == 0:
                return self.n
            return pow(value(t[1]), value(t[0]) + self.mod, self.mod)

        h = 1
        for c in counts:
            h = h * value(c) % self.period
        self.height = self.cut + (h - self.cut) % self.period
        self.edges["out"] = set()
        self.schedule("out")
        while self.todo:
            self.limit -= 1
            if self.limit < 0:
                raise Outside
            key = self.current = self.todo.popleft()
            self.pending.remove(key)
            result = self.expand(key)
            old = self.edges[key]
            if not old.issuperset(result):
                old.update(result)
                if len(old) > 24:
                    raise Outside
                for other in self.users[key]:
                    self.schedule(other)
                if type(key) == tuple and key[1][3] is not None:
                    self.schedule(key)
        return self.edges["out"]


def shapes(f):
    if lam(f):
        try:
            for (cs, op, seed), finish in towers(f[0]):
                try:
                    yield cs, parse(op, (X, N)), parse(seed, (N,)), finish
                except Outside:
                    pass
        except Outside:
            pass


def shift(v, amount):
    if v[0] == "k":
        return "k", shift(v[1], amount)
    if v[0] != "l" or v[1] <= 0:
        return v
    return "l", -v[1] if amount is None else v[1] + amount, *v[2:]


def indices(v):
    while v[0] == "k":
        v = v[1]
    return [v[1]] if v[0] == "l" and v[1] > 0 else []


class Offset(Table):
    """Positive indices share one unbounded additive parameter. -i is exact."""

    def level(self, i):
        if i == 0:
            return self.run(self.seed, 0)
        if i > 0 and i < self.cut:
            raise Outside
        return {("l", i, self.step[1], None)}

    def run(self, t, i, b=None):
        if t == X:
            return self.level(i - 1 if i > 0 else i + 1)
        return super().run(t, i, b)

    def call(self, x, y):
        self.fuel -= 1
        if self.fuel < 0:
            raise Outside
        if x[0] != "l":
            return super().call(x, y)
        _, i, body, count = x
        if count is not None:
            op = {("l", i, body, None)}
            v = {y}
            for _ in range(self.minimum + (count - self.minimum) % self.mod):
                v = self.apply(op, v)
            total = set(v)
            while v:
                for _ in range(self.mod):
                    v = self.apply(op, v)
                v -= total
                total.update(v)
            return total
        if body != self.step[1] or i == 0:
            return self.run(body, i, y)
        ids = indices(x) + indices(y)
        if ids:
            if min(ids) < self.cut or max(ids) - min(ids) > 24:
                raise Outside
            d = -((min(ids) - self.cut) // self.period) * self.period
            x, y = shift(x, d), shift(y, d)
        return self.use(("edge", x, y))

    def expand(self, key):
        self.fuel = 10000
        if self.step[0] != "l":
            raise Outside
        if key == "out":
            return self.run(self.finish, self.height + 1)
        _, x, y = key
        if not (indices(x) or indices(y)):
            return self.run(x[2], x[1], y)
        result = set(self.call(shift(x, None), shift(y, None)))
        u, v = shift(x, self.period), shift(y, self.period)
        result.update(self.run(u[2], u[1], v))
        if any(indices(z) for z in result):
            raise Outside
        return result


def proof(shape, k, param):
    relative, mod, period = param
    if relative not in (0, 1) or (mod, k, period) not in (
        (2, 4, 2),
        (6, 6, 3),
        (12, 8, 2),
    ):
        return False
    for n in range(k, k + mod):
        table = (Offset if relative else Table)(n, mod, k, period, k, 2600)
        try:
            v = table.solve(shape)
            if not v or not all(y[0] == N or y == ("k", ID) for y in v):
                return False
        except (Outside, RecursionError):
            return False
    return True


def decide(f):
    for j, shape in enumerate(shapes(f)):
        for rel, mod, k, p in ((0, 2, 4, 2), (1, 2, 4, 2), (1, 12, 8, 2)):
            if proof(shape, k, (rel, mod, p)):
                return k, (j, rel, mod, p)
