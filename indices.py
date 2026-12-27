"""Extract recurrences for Church indices by symbolic execution. See note 29."""
from itertools import count
from scale import Unknown
from symbolic import app, lam, I, numeric
from scale import X
import atlas

N = numeric(X)
ZERO = atlas.numeral(0)


def plus(x, y):
    return y if x == 0 else x if y == 0 else ('+', x, y)


def times(x, y):
    if x == 0 or y == 0:
        return 0
    if x == 1 or y == 1:
        return y if x == 1 else x
    return ('*', x, y)


def power(x, y):
    if x == 1 or y == 0:
        return 1
    if y == 1:
        return x
    if type(x) == tuple and x[0] == '^':
        return power(x[1], times(x[2], y))
    return ('^', x, y)


def lower(x, start):
    # Repeated squaring can produce an exponentially large unfolded tree.
    # x keeps every reachable node alive throughout this identity-based scan.
    seen = {}

    def visit(t):
        if type(t) == int:
            return min(6, t)
        if t == 'n':
            return min(6, start)
        if type(t) != tuple or t[0] not in ('+', '*', '^', '-'):
            return 1
        key = id(t)
        if key not in seen:
            op, a, b = t
            i, j = visit(a), visit(b)
            seen[key] = (max(1, i - b) if op == '-' else
                         min(6, {'+':i+j, '*':i*j, '^':i**j}[op]))
        return seen[key]

    return visit(x)


def contains(v, x):
    # Hashing the tuple itself would also unfold the entire expression.
    seen = set()
    todo = [x]
    while todo:
        t = todo.pop()
        if v == t:
            return True
        if type(t) == tuple and id(t) not in seen:
            seen.add(id(t))
            todo.extend(t)
    return False


def iteration(k, seed, v, body):
    if body == v:
        return seed
    if not contains(v, body):
        return body
    if type(body) == tuple and body[0] in ('+', '*', '^'):
        op, x, y = body
        if x == v and not contains(v, y):
            if op == '+':
                return plus(seed, times(k, y))
            if op == '*':
                return times(seed, power(y, k))
            return power(seed, power(y, k))
    return ('iter', k, seed, v, body)


def render(x, env=()):
    if type(x) != tuple:
        return str(x)
    if x[0] == 'v':
        return 'x' + str(env.index(x))
    if x[0] == 'iter':
        _, k, seed, v, body = x
        return (f'iter({render(k,env)}, {render(seed,env)}, '
                f'x{len(env)} -> {render(body,env+(v,))})')
    op, a, b = x
    return f'({render(a,env)}{op}{render(b,env)})'


def evaluate(x, n, env=None):
    """Small independent replay of arithmetic expressions."""
    env = {} if env is None else env
    def ev(t):
        if type(t) == int:
            return t
        if t == 'n':
            return n
        if t[0] == 'v':
            return env[t]
        if t[0] == 'iter':
            _, k, seed, v, body = t
            steps = ev(k)
            if steps > 80:
                raise Unknown
            val = ev(seed)
            for _ in range(steps):
                val = evaluate(body, n, {**env, v:val})
            return val
        a, b = ev(t[1]), ev(t[2])
        if t[0] == '^' and b > 20000:
            raise Unknown
        res = {'+':int.__add__, '-':int.__sub__, '*':int.__mul__, '^':int.__pow__}[t[0]](a,b)
        if res.bit_length() > 20000:
            raise Unknown
        return res
    return ev(x)


def extract(f, minimum=2):
    """Return a positive-input index expression or raise Unknown."""
    serial = count()
    fuel = 2600
    depth = 0

    def run(t, env):
        if type(t) == int:
            return env[t]
        if t == N:
            return ('num', 'n')
        if t == ZERO:
            return ('num', 0)
        if t == I:
            return ('id',)
        if app(t):
            return apply(run(t[0], env), run(t[1], env))
        if not lam(t):
            raise Unknown
        return probe(('lam', t[0], env))

    def probe(g):
        nonlocal depth
        if g[0] not in ('lam', 'it') or depth >= 3:
            return g
        depth += 1
        try:
            i = next(serial)
            h = apply(g, ('f', i))
            if h[0] in ('lam','it','id','map'):
                z = apply(h, ('x', i, 0))
                if z[:2] == ('x', i):
                    return ('num', z[2])
            # A closure can be an iterated application of an *outer* f.
            z = apply(g, ('x', i, 0))
            if z[0] == 'chain' and z[3] == ('x', i, 0):
                return ('map', z[1], z[2])
        except Unknown:
            pass
        finally:
            depth -= 1
        return g

    def compose(k, g):
        if k == 0:
            return ('id',)
        if g[0] == 'id':
            return g
        if g[0] == 'num':
            return ('num', 0 if g[1] == 0 else power(g[1], k))
        if g[0] == 'it':
            return compose(times(k, g[1]), g[2])
        if g[0] == 'f':
            return ('map', g[1], k)
        if g[0] == 'map':
            return ('map', g[1], times(k, g[2]))
        return ('it', k, g)

    def repeat(k, op, x):
        if k == 1:
            return apply(op, x)
        if x[0] == 'num' and x[1] != 0:
            v = ('v', next(serial))
            try:
                y = apply(op, ('num', v))
                if y[0] == 'num' and y[1] != 0:
                    return ('num', iteration(k, x[1], v, y[1]))
            except Unknown:
                pass
        y = apply(op, x)
        if y == x or apply(op, y) == y:
            return y
        if lower(k, minimum) >= 2:
            return repeat(('-', k, 1), op, y)
        raise Unknown

    def apply(g, x):
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise Unknown
        tag = g[0]
        if tag == 'num':
            return compose(g[1], x)
        if tag == 'id':
            return x
        if tag == 'lam':
            return run(g[1], (x,) + g[2])
        if tag in ('map', 'f'):
            k = 1 if tag == 'f' else g[2]
            if x[:2] == ('x', g[1]):
                return ('x', g[1], plus(k, x[2]))
            if x[:2] == ('chain', g[1]):
                return ('chain', g[1], plus(k, x[2]), x[3])
            return ('chain', g[1], k, x)
        if tag == 'it':
            return repeat(g[1], g[2], x)
        raise Unknown

    v = probe(run((f, N), ()))
    if v[0] != 'num':
        raise Unknown
    return v[1]
