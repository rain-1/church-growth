"""Positive tail rules for the 42-bit strict census. See note 223."""
from collections import defaultdict, deque
from functools import lru_cache

import word_bound
from ait_replay import output
from atlas import numeral
from blocks_bound import descending
from levels41 import Outside, factor
from proof37 import homogeneous
from stages41 import N, B, ID, parse
from strict40special import Marked, at, numerical
from symbolic import I, K, app, free, lam, replace, small
from tier35 import simplify


def prefix(t, minimum):
    try:
        return all(type(output(t, n, limit=100000)) is int for n in range(minimum))
    except (TimeoutError, ValueError):
        return False


def towers(t, n, mod=2, minimum=2):
    """Compile a whole tree of repeated stages, accepting shared subtrees."""
    steps = {}

    def visit(t):
        if homogeneous(t):
            return parse(t, (N,))
        if t == I:
            return ID
        if lam(t) and t[0] == 1:
            return "k", N
        if not app(t):
            raise Outside
        pair = factor(t)
        if not pair:
            return "a", visit(t[0]), visit(t[1])
        _, step, seed = pair
        if not (lam(step) and descending(step[0])):
            raise Outside

        def base(v):
            if homogeneous(v):
                return parse(v, (N,))
            if v == I:
                return ID
            if lam(v) and not free(v[0]):
                return "k", base(replace(v[0], I))
            raise Outside

        seed = base(seed)

        def compile(t):
            if type(t) is int and t in (0, 1, 2):
                return (B, ("prev", seed), N)[t]
            if t == I:
                return ID
            if app(t):
                return "a", compile(t[0]), compile(t[1])
            if t == ((0, 2),):
                return "l", ("a", B, ("prev", seed))
            if lam(t) and not free(t[0]):
                return "k", compile(replace(t[0], I))
            raise Outside

        body = compile(step[0])
        if steps.setdefault(seed, body) != body:
            raise Outside
        # Every nonempty product of tree counts has the input parity.
        return at(n, seed)

    expr = visit(t)
    if not steps:
        raise Outside
    return Marked(n, mod, minimum, False).solve(((), steps, None, expr))


ZERO, ONE = numeral(0), numeral(1)


def tagged(f):
    return type(f) is tuple and len(f) == 3


def compressed(t, n, mod=2):
    """β-normalization with indices >=2 compressed by congruence."""
    assert mod in (1, 2, 6)
    fuel = 1200

    def many(r):
        return "n", r % mod, None

    def power(f, r):
        if f in (ONE, I) or (lam(f) and not free(f[0])):
            return f
        if tagged(f):
            if f[0] == "n":
                return many(pow(f[1], r % mod + mod, mod))
            return "p", f[1] * r % mod, f[2]
        return "p", r % mod, f

    def abstraction(t):
        if tagged(t) and t[2] == 0:
            return many(t[1])
        if app(t) and t[1] == 0:
            f = t[0]
            if (lam(f) or tagged(f)) and not free(f):
                return replace(f, I)
        return (t,)

    @lru_cache(1200)
    def norm(t):
        nonlocal fuel
        fuel -= 1
        if fuel < 0 or not small(t, 150):
            raise Outside
        if type(t) is int or (tagged(t) and t[0] == "n"):
            return t
        if lam(t):
            return abstraction(norm(t[0]))
        if tagged(t):
            return power(norm(t[2]), t[1])
        return apply(norm(t[0]), norm(t[1]))

    def variable(f):
        if tagged(f) and f[0] == "p":
            return f[2], f[1]
        return f, 1

    def apply(f, x):
        if lam(f):
            return norm(replace(f[0], x))
        if tagged(f):
            if f[0] == "n":
                return power(x, f[1])
            g = f[2]
            if lam(g):
                y = x
                for _ in range(2 + (f[1]-2) % mod):
                    y = apply(g, y)
                z = y
                for _ in range(mod):
                    z = apply(g, z)
                if z == y:
                    return y
        # The two occurrences must denote the very same operator.
        # Here we only combine copies of a rigid variable.
        if app(x):
            b, r = variable(f)
            c, s = variable(x[0])
            if type(b) is int and b == c:
                return power(b, r + s), x[1]
        return f, x

    try:
        index = ZERO if n == 0 else ONE if n == 1 else many(n)
        y = norm(replace(t[0], index)) if lam(t) else norm((t, index))
        return y in (ZERO, ONE) or (tagged(y) and y[0] == "n")
    finally:
        norm.cache_clear()


class Flow:
    """Closure analysis. A separate proof must justify termination."""

    def __init__(self, n, cutoff, mod, period, minimum):
        assert n >= minimum >= 2 and period >= 1 and mod in (2, 6)
        self.n = n % mod
        self.cutoff, self.mod, self.period, self.minimum = cutoff, mod, period, minimum
        self.values = defaultdict(set)
        self.users = defaultdict(set)
        self.work = deque(["out"])
        self.pending = {"out"}
        self.fuel = 6000

    def add(self, key, values):
        row = self.values[key]
        if not row.issuperset(values):
            row.update(values)
            if len(row) > 24:
                raise Outside
            for other in self.users[key]:
                self.schedule(other)

    def use(self, key):
        self.users[key].add(self.current)
        if key not in self.values and key[0] == "app":
            self.schedule(key)
        return self.values[key]

    def schedule(self, key):
        if key not in self.pending:
            self.work.append(key)
            self.pending.add(key)

    def closure(self, body, env):
        env = tuple(x if free(body, i+1) else None for i, x in enumerate(env))
        d = 0
        for x in env:
            if x is None:
                continue
            if x[0] == "p":
                x = x[1]
            if x[0] in ("l", "k"):
                d = max(d, x[2] + 1)
        if d >= self.cutoff:
            d = self.cutoff + (d-self.cutoff) % self.period
        tag = ("l", body, d)
        self.add(("env", tag), {env})
        return {tag}

    def run(self, t, env):
        if type(t) is int:
            return {env[t]}
        if app(t):
            return self.apply(self.run(t[0], env), self.run(t[1], env))
        if t == I:
            return {ID}
        if not free(t[0]):
            return {self.constant(v) for v in self.run(t[0], (None,) + env)}
        return self.closure(t[0], env)

    def constant(self, v):
        if v[0] == "k" and v[1][0] == "k" and v[1][1][0] == "k":
            raise Outside
        return "k", v, 0

    def call(self, x, y):
        self.fuel -= 1
        if self.fuel < 0:
            raise Outside
        if x == ID:
            return (y,)
        if x[0] == "k":
            return (x[1],)
        if x[0] == N:
            if y[0] == N:
                return ((N, pow(y[1], x[1]+self.mod, self.mod)),)
            if y == ID or y[0] == "k":
                return (y,)
            if y[0] == "p":
                return (("p", y[1], x[1]*y[2] % self.mod),)
            return (("p", y, x[1]),)
        return self.use(("app", x, y))

    def apply(self, a, b):
        return {u for x in a for y in b for u in self.call(x, y)}

    def compute(self, f, key):
        if key == "out":
            return self.apply(self.run(f, ()), {(N, self.n)})
        _, x, y = key
        if x[0] == "l":
            return {v for env in tuple(self.use(("env", x)))
                    for v in self.run(x[1], (y,) + env)}
        _, g, k = x
        z = {y}
        for _ in range(self.minimum + (k-self.minimum) % self.mod):
            z = self.apply({g}, z)
        v = self.use(key)
        for _ in range(self.mod):
            v = self.apply({g}, v)
        return z | v

    def solve(self, f):
        while self.work:
            key = self.current = self.work.popleft()
            self.pending.remove(key)
            self.add(key, self.compute(f, key))
        return self.values["out"]


def flow(f, configs=((2, 2, 2, 2), (2, 6, 6, 2))):
    words = word_bound.prove(f)
    for cutoff, mod, period, minimum in configs:
        try:
            for n in range(minimum, minimum+mod):
                tb = Flow(n, cutoff, mod, period, minimum)
                result = tb.solve(f)
                if not result or any(v[0] != N and v != ("k", ID, 0) for v in result):
                    break
                if not words and not size_change(tb):
                    break
            else:
                if prefix(f, minimum):
                    return "word-flow" if words else "size-change-flow"
        except (Outside, RecursionError):
            pass


# A row compares one result height with three input heights in order
# x, y and max(x, y). Entries 0, 1, 2 mean unknown, <= and <.
def meet(x, y):
    return tuple(map(min, x, y))


def inc(bounds):
    return tuple(max(0, v-1) for v in bounds)


def dec(bounds):
    return tuple(min(2, 2*v) for v in bounds)


@lru_cache(4096)
def through(row, source):
    """Transport a height inequality along one edge."""
    return tuple(max(min(2, x+y-1) if x and y else 0
                     for x, y in zip(row, col))
                 for col in zip(*source))


@lru_cache(4096)
def chain(next_edge, edge):
    return tuple(through(row, edge) for row in next_edge)


def terminating(edges):
    """Size-change termination with max(height(x), height(y)) as third size."""
    paths = defaultdict(set)
    work = deque((u, v, e) for u, row in edges.items() for v, e in row)
    n = 0
    while work:
        u, v, e = work.popleft()
        if e in paths[u, v]:
            continue
        n += 1
        if n > 3000:
            raise Outside
        if u == v and not any(e[i][i] == 2 for i in range(3)) and chain(e, e) == e:
            return False
        paths[u, v].add(e)
        for w, tail in edges[v]:
            work.append((u, w, chain(tail, e)))
    return True


STRONG = (2, 2, 2)
LEFT, RIGHT = (1, 0, 1), (0, 1, 1)


def size_change(table):
    """Infer upper bounds on finite answers, then rule out infinite calls."""
    bound = {key: STRONG for key in table.values if key[0] == "app"}

    def estimate(key):
        _, x, y = key
        targets = set()
        low = 1 if y == ID or y[0] == N else 2
        zero = (2, low, 2)

        def value(v, b):
            return v, zero if v == ID or v[0] == N else b

        def apply(src, arg):
            result = set()
            for a, ab in src:
                for b, bb in arg:
                    if a == ID or a[0] == N:
                        vals, h = table.call(a, b), bb
                    elif a[0] == "k":
                        vals, h = (a[1],), dec(ab)
                    else:
                        q = ("app", a, b)
                        edge = (ab, bb, meet(ab, bb))
                        targets.add((q, edge))
                        vals, h = table.values[q], through(bound[q], edge)
                    result.update(value(v, h) for v in vals)
            return result

        def run(t, env):
            if type(t) is int:
                return {env[t]}
            if app(t):
                return apply(run(t[0], env), run(t[1], env))
            if t == I:
                return {(ID, zero)}
            if not free(t[0]):
                return {(table.constant(v), inc(h)) for v, h in run(t[0], (None,)+env)}
            h = zero
            for i, v in enumerate(env):
                if free(t[0], i+1):
                    h = meet(h, v[1])
            untagged = tuple(v[0] if v else None for v in env)
            return {(v, inc(h)) for v in table.closure(t[0], untagged)}

        # Entering an environment exposes strictly smaller captures.
        if x[0] == "l":
            vals = set()
            for captured in table.values["env", x]:
                env = tuple(value(v, dec(LEFT)) if v is not None else None for v in captured)
                vals.update(run(x[1], (value(y, RIGHT),) + env))
        else:
            g = {value(x[1], LEFT)}
            vals = {value(y, RIGHT)}
            for _ in range(table.minimum + (x[2]-table.minimum)%table.mod):
                vals = apply(g, vals)
            # A longer power has a finite prefix in this same cell.
            # The prefix is shorter, so only calls of g induce edges.
            extra = {value(v, bound[key]) for v in table.values[key]}
            for _ in range(table.mod):
                extra = apply(g, extra)
            vals |= extra
        h = STRONG
        for v, q in vals:
            h = meet(h, q)
        return targets, h

    table.fuel = 50000
    while True:
        changed = False
        edges = {}
        for key in bound:
            edges[key], answer = estimate(key)
            weak = meet(answer, bound[key])
            if weak != bound[key]:
                bound[key] = weak
                changed = True
        if not changed:
            return terminating(edges)


def reset(t):
    """The diagonal of every positive stage reduces to K seed."""
    if not (app(t) and app(t[0]) and t[0][0] == t[0][1]):
        return False
    a = t[0][0]
    parts = factor(a)
    return bool(parts and homogeneous(parts[2]) and parts[1] == ((0, (0, (2,))),))


def stack_maps(t):
    """Synthesize a predecessor bound on K-stack depth, including zero."""
    if not (app(t) and homogeneous(t[1])):
        return False
    parts = factor(t[0])
    if not parts or parts[2] != (0, K) or not lam(parts[1]):
        return False

    def drop(t):
        # depth 0 has arbitrary drop. Only distinguish 0 from >=1 here.
        if t in (0, 2):
            return True
        if not app(t):
            raise Outside
        x, y = t
        if x == 1:
            def argument(a):
                return a in (0, 2) or (app(a) and all(map(argument, a)))
            if not argument(y):
                raise Outside
            return False
        # Both subtrees must have the bound k. The right branch sets
        # the answer when the left-hand depth actually vanishes.
        drop(x)
        return drop(y)

    return drop(parts[1][0])


def stack_orbits(t):
    """Recognize pure numeral-tree clocks on stacks of constants."""
    parts = factor(t)
    if not parts:
        return
    counts, step, seed = parts
    if app(seed) and seed[0] == (0, K) and homogeneous(seed[1]):
        if step in ((0, 0), (0, ((1, 0),)), (0, (1,))):
            return "stack-parity"

    # A clock Q = product of tree counts. Q K builds Q wrappers,
    # and Q applications of λx.x I consume all but the last one.
    def strip(t):
        while app(t) and homogeneous(t[0]):
            t = t[1]
        return t

    if strip(seed) == K and step in ((0, I), (0, (1, I))):
        x = seed
        for c in counts:
            if not app(x) or x[0] != c:
                return
            x = x[1]
        if x == K:
            return "stack-identity"

    if seed != 0 or any(c != 0 for c in counts):
        return
    force = (1, K), I
    if step == (0, force) and len(counts) % 2:
        return "stack-recharge"
    # Z_j = K^j I. Discover a long initial stack and the number of
    # arguments taken off a sufficiently long stack at every update.
    # A nested map λc.b(K c) reduces to K for b=M or I.
    def translate(t, v):
        if t == 0:
            return v
        if t == 1:
            return 1
        if t in (I, K, ((1, (1,)),)):
            return I if t == I else K
        if not app(t):
            raise Outside
        x, y = translate(t[0], v), translate(t[1], v)
        if x == I or (x == 1 and (y == I or y == (K, I))):
            return y
        return x, y

    def first(t):
        while app(t) and t[0] == 1:
            t = t[1]
        if not (app(t) and t[1] == I):
            raise Outside
        t = t[0]
        d = 0
        while app(t) and t[0] == 1:
            t = t[1]
            d += 1
        if t != K:
            raise Outside
        return d

    def count(t):
        if app(t) and t[0] == 1:
            return count(t[1])
        d = 0
        while app(t):
            t = t[0]
            d += 1
        if t != 0:
            raise Outside
        return d

    if first(translate(step, 1)) != len(counts):
        return
    d = count(step)
    if d == 1:
        return "stack-one"
    if d == 2 and len(counts) % 2 == 0 and translate(step, I) == (K, I):
        x = step
        while app(x) and x[0] == 1:
            x = x[1]
        if x[1] in (I, (1, I)):
            return "stack-two"


def composition_tree(t, eta=False):
    """Positive numerals and word builders preserve all Church inputs."""
    if app(t):
        a, b = t
        return composition_tree(b, eta) and (
            (lam(a) and bool(homogeneous(a[0]))) or composition_tree(a, eta))
    if not (lam(t) and lam(t[0])):
        return False

    def times(v):
        while app(v) and v[0] == 1:
            v = v[1]
        return v

    body = t[0][0]
    v = times(body)
    if v == 0:
        return v != body
    if not lam(v):
        return False
    if v[0] != 0 and times(v[0]) == 0:
        return True
    # In λg x.g^m(λz.(g^r x) z), r must be positive. On every word g
    # the term g^r x already has a lambda head, even with x rigid.
    if eta and app(v[0]) and v[0][1] == 0:
        a = v[0][0]
        if app(a):
            while app(a) and a[0] == 2:
                a = a[1]
            return a == 1
    return False


def prove(t):
    """Prove strict numericality of closed t or return None."""
    if composition_tree(t):
        return "yes", "composition-tree"
    for mod in (1, 2, 6):
        try:
            if all(compressed(t, k, mod) for k in (*range(2, 2+mod), 0, 1)):
                return "yes", f"compressed-spine-{mod}"
        except (Outside, RecursionError):
            pass
    forms = tuple(dict.fromkeys((simplify(t), t)))
    for f in forms:
        if not lam(f):
            continue
        try:
            rule = "stack-maps" if stack_maps(f[0]) else stack_orbits(f[0])
            if rule and prefix(t, 2):
                return "yes", rule
        except Outside:
            pass
        if reset(f[0]) and prefix(t, 2):
            return "yes", "constant-diagonal"
        try:
            if all(numerical(towers(f[0], n)) for n in (2, 3)) and prefix(t, 2):
                return "yes", "marked-forest"
        except (Outside, RecursionError):
            pass
    for f in forms:
        if hit := flow(f):
            return "yes", hit
    return None



def prove_tail(t):
    """Retry unresolved sources with guarded expansions and shorter colours."""
    if composition_tree(t, eta=True) and not composition_tree(t):
        return "yes", "guarded-composition"
    for f in dict.fromkeys((simplify(t), t)):
        if hit := flow(f, ((1, 2, 2, 2), (0, 2, 1, 2), (0, 2, 2, 2))):
            return "yes", "short-" + hit
    return None
