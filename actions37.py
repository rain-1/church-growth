"""Finite action vectors for a whole tail of iterators. See report 307."""
from functools import lru_cache
from itertools import product
from math import gcd

from symbolic import app, free, lam
from tier35 import reduce_pass
from frontier37 import contract
from screen37 import simplify

# B, L, N, A and U (all terms). U is implicit. B entails every tag.
B, L, N, A, U = range(5)
TAGS = (15, 2, 4, 8, 0)
INPUT = -1


def mask(x):
    return (4 if x == INPUT else x) if type(x) is int else x[0]


def choices(s):
    return [U] + [i for i in range(U) if s & (1 << i)]


CHOICES = [choices(x) for x in range(16)]


def union(row, m):
    s = 0
    for i in CHOICES[m]:
        s |= row[i]
    return s


def tail(row, x, r, mod):
    """Meet of every reachable cycle entry at late times n = r mod mod."""
    orbit = []
    while x not in orbit:
        orbit.append(x)
        x = union(row, x)
    start = orbit.index(x)
    step = gcd(len(orbit)-start, mod)
    out = TAGS[B]
    for i in range(start, len(orbit)):
        if (i-r) % step == 0:
            out &= orbit[i]
    return out


class Model:
    def __init__(self, a):
        if len(a) != 5 or any(i not in range(5) for i in a):
            raise ValueError(a)
        self.name = "".join(map(str, a))
        self.rows = tuple(tuple(TAGS[i] for i in row) for row in
                          ((B,)*5, (B,)*5, (L, L, N, U, U), a, (U,)*5))
        self.action = tuple(tuple(self.join(s, i) for i in range(5)) for s in range(16))

    def join(self, s, i):
        z = 0
        for t in CHOICES[s]:
            z |= self.rows[t][i]
        return z

    @lru_cache(120000)
    def arrow(self, row):
        s = 0
        for t in (L, N, A):
            if all((actual & need) == need for actual, need in zip(row, self.rows[t])):
                s |= TAGS[t]
        # Include the consequences of all the rows that were proved.
        return s, tuple(x | y for x, y in zip(row, self.action[s]))

    @lru_cache(120000)
    def power(self, row, r, mod):
        return self.arrow(tuple(tail(row, x, r, mod) for x in TAGS))

    def call(self, a, b, r, mod):
        if a == INPUT:
            if b == INPUT:
                return TAGS[N]
            row = self.action[b] if type(b) is int else b[1]
            return self.power(row, r, mod)
        row = self.action[a] if type(a) is int else a[1]
        return union(row, mask(b))

    def check(self, body, r=0, mod=1):
        @lru_cache(1024)
        def run(t, e):
            if type(t) is int:
                return e[t]
            if app(t):
                return self.call(run(t[0], e), run(t[1], e), r, mod)
            if not free(t[0]):
                return self.arrow((run_mask(t[0], (0,) + e),)*5)
            return self.arrow(tuple(run_mask(t[0], (x,) + e) for x in TAGS))

        def run_mask(t, e):
            return mask(run(t, e))

        result = run(body, (INPUT,))
        run.cache_clear()
        original = result
        for probes in range(3):
            if mask(result) & 1:
                return probes
            result = self.call(result, 0, r, mod)
        # With D x = x x and M a positive numeral, C_k D M normalizes
        # and is numerical. K M discards its argument for positive k.
        # The divergent operand has every guarantee (mask 15).
        square = self.arrow(tuple(union(self.action[x], x) for x in TAGS))
        const = self.arrow((TAGS[N],)*5)
        for name, op, seed in (("square", square, INPUT), ("erase", const, TAGS[B])):
            out = self.call(self.call(original, op, r, mod), seed, r, mod)
            if mask(out) & (1 | 2):
                return name


def bodies(f):
    g = simplify(f)

    def size(t):
        if type(t) is int:
            return 1
        if lam(t):
            return 1 + (5 if free(t[0]) else 1)*size(t[0])
        return 1 + size(t[0]) + size(t[1])

    ts = (g, f, reduce_pass(f), contract(f))
    out = dict.fromkeys(t[0] if lam(t) else (t, 0) for t in ts)
    return [t for t in out if size(t) <= 1500]


def models():
    for first, number, square in product((B, L, U), (N, U, L, B, A), (B, L, A, U)):
        yield Model((first, first, number, square, U))


def prove(f, tables):
    variants = bodies(f)

    def find(r, mod):
        for table in tables:
            for i, t in enumerate(variants):
                p = table.check(t, r, mod)
                if p is not None:
                    return f"{table.name}.{i}.{p}"

    if cert := find(0, 1):
        return cert
    path = []
    for i in range(6):
        cert = find(i, 6)
        if not cert:
            return
        path.append(cert)
    return "/".join(path)
