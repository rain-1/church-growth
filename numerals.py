"""Recognize exact Church numeral outputs without eta. See report 27."""
from collections import Counter
import csv

import atlas
import blc
from families import PUSH
from scale import Unknown, X, power, ONE, sub, scalar
from symbolic import normalize, num, lam, app, Split, I, K, replace, small, free
from strata import N, tail_representative

ZERO = atlas.numeral(0)


def concrete(f, n, fuel=5000):
    """Read just the two binders and the unary spine with rigid f and x."""
    t, env = (f, atlas.numeral(n)), ()
    args = []
    depth = 0
    for _ in range(fuel):
        if type(t) == int:
            if t < 0:
                if t == -1 and len(args) == 1 and depth == 2:
                    t, env = args.pop()
                else:
                    return t == -2 and not args and depth == 2
            else:
                t, env = env[t]
        elif app(t):
            args.append((t[1], env))
            t = t[0]
        else:
            if args:
                value = args.pop()
            elif depth < 2:
                depth += 1
                value = -depth, ()
            else:
                return False
            t, env = t[0], (value,) + env
    return None


# P is an arbitrary positive numeral. F and X0 stand for rigid variables.
# X1 is a nonempty chain of applications of F ending in X0.
P, Z, ID, F, X0, X1, OTHER = range(7)
BAD = -1
POWER = power(X, X)


def abstract(t, minimum=1):
    """Check for a numeral by induction over arbitrary positive iterates."""
    fuel = 800

    probing = False

    def probe(value):
        nonlocal probing
        if probing or type(value) != tuple:
            return value
        probing = True
        try:
            tag = numeral(value)
            return value if tag == BAD else tag
        except Unknown:
            return value
        finally:
            probing = False

    def run(v, env):
        if type(v) == int:
            return env[v]
        if num(v):
            return P
        if v == ZERO:
            return Z
        if v == I:
            return ID
        if lam(v):
            return probe(('lambda', v[0], env))
        if app(v):
            return apply(run(v[0], env), run(v[1], env))
        op = run(v[2], env)
        it = iterate(op)
        if len(v) == 3:
            return it
        x = run(v[3], env)
        # Peel a guaranteed prefix, leaving at least one iteration.
        lower = minimum if v[1] == X else minimum**minimum if v[1] == POWER else 1
        for _ in range(min(lower - 1, 5)):
            x = apply(op, x)
        return apply(it, x)

    def iterate(g):
        if g in (P, Z, ID):
            return g
        return ('iterate', g)

    def apply(g, x):
        nonlocal fuel
        fuel -= 1
        if fuel < 0:
            raise Unknown
        if g == P:
            return iterate(x)
        if g == Z:
            return ID
        if g == ID:
            return x
        if g == F and x in (X0, X1):
            return X1
        if g in (F, X0, X1, OTHER):
            return OTHER
        if type(g) == tuple:
            if g[0] == 'lambda':
                return run(g[1], (x,) + g[2])
            op = g[1]
            y = apply(op, x)
            if y == x or apply(op, y) == y:
                return y
        raise Unknown

    def numeral(v):
        if v in (P, Z):
            return v
        if v == ID or type(v) == tuple:
            step = apply(v, F)
            if step == ID or type(step) == tuple:
                end = apply(step, X0)
                if end in (X0, X1):
                    return Z if end == X0 else P
        return BAD

    value = run(t, ())
    probing = True
    return numeral(value)


def spine_rule(t):
    """For C_e (λa b.E), follow the head through arbitrary iterations."""
    if not (type(t) == tuple and len(t) == 3 and t[0] == 'i'):
        return None
    op = t[2]
    if lam(op) and type(op[0]) == tuple and op[0][0] == 'i':
        inner = op[0][2]
        if lam(inner) and app(inner[0]):
            h = inner[0]
            while app(h):
                h = h[0]
            if h == 0:
                # The last outer step gives λb.b ... with a nonempty stack.
                return BAD
    if not (lam(op) and lam(op[0])):
        return None
    h = body = op[0][0]
    if not free(body):
        return BAD
    args = []
    while app(h):
        args.append(h[1])
        h = h[0]
    if h != 1 or not args:
        return None
    if len(args) > 1:
        return BAD
    # A nonempty chain of a's realizes a composition power.
    x = body
    while app(x) and x[0] == 1:
        x = x[1]
    if x == 0:
        return P
    # The final argument is an abstraction, or b with a nonempty stack.
    y = args[0]
    if lam(y) or num(y) or (type(y) == tuple and len(y) == 3):
        return BAD
    while app(y):
        y = y[0]
    if y == 0:
        return BAD


def classify(t, minimum=1):
    try:
        return abstract(t, minimum)
    except (Unknown, RecursionError):
        return spine_rule(t)


def tail(f, minimum=2):
    try:
        return [normalize((f, N), minimum=minimum, power_cycles=True)]
    except Split:
        return [normalize((f, N), i, minimum, power_cycles=True) for i in range(12)]


def proof(f, minimum=2):
    if classify((f, N)) in (P, Z):
        return 'direct'
    try:
        ts = tail(f, minimum)
        if all(classify(t, minimum) in (P, Z) for t in ts):
            return 'cycle' if len(ts)>1 else 'reduction'
    except (Unknown, RecursionError):
        pass


def triple_exchange(f):
    """At three, U = R^3 A yields one binder in U^3 C3 and U C3 B."""
    three = atlas.numeral(3)
    exchange = (((0, 1),),)

    def positive(t):
        try:
            return abstract(t) == P
        except (Unknown, RecursionError):
            return False

    def triple(t):
        return app(t) and t[0] == (three, exchange) and positive(t[1])

    if not lam(f):
        return False
    t = blc.subst(f[0], three)
    if not app(t) or not app(t[0]) or not positive(t[1]):
        return False
    a, b = t[0]
    return (a == three and triple(b) and t[1] == three) or (triple(a) and b == three)


def strict(f, scores=()):
    for i, v in enumerate(scores):
        if v.isdigit() and int(v)%5!=1:
            return 'size', i
    for n in (0, 1):
        ok = concrete(f, n)
        if ok is False:
            return 'shape', n
        if ok is None:
            return 'open', n
    if triple_exchange(f):
        return 'exchange', 3
    for minimum in (2, 8):
        rule = proof(f, minimum)
        if rule:
            return rule, minimum
        if minimum == 2:
            for n in range(2, 8):
                ok = concrete(f, n)
                if ok is False:
                    return 'shape', n
                if ok is None:
                    return 'open', n
    return 'open', 8


def obstructed(t):
    """Find a wrong head in the first few outer steps, for every n >= 8."""
    # At most three copies are needed to expose many binder obstructions.
    # An opaque remainder may contain free variables. Never inspect its head.
    hole = ('?', None, I)

    def lower(e):
        if e == sub(X, ONE):
            return 7
        # Monotone nonnegative sums. Stop growing as soon as we get to 3.
        total = 0
        for m, c in e:
            if c < 0 or int(c) != c:
                return 0
            for p, exponent in m:
                k = lower(exponent)
                if p < 0 or k == 0:
                    return 0
                c = min(3, c * min(3, p or 8) ** min(2, k))
            total += c
        return min(3, int(total))

    if t in (('r', X, ((0, K),), N), ('r', X, (((1, (1,)),),), N)):
        # Respectively K² K and λb.K^n b, where K only adds unused binders.
        return True
    # Discarding a fixed number of arguments still leaves three binders.
    op, arity = t, 0
    while app(op):
        op, arity = op[0], arity + 1
    if type(op) == tuple and len(op) == 4 and op[2] == K:
        if op[1] in (X, POWER, sub(X, ONE)) and arity <= 4:
            return True

    def copies(e, op, seed):
        k = scalar(e)
        if k is not None and 1 <= k <= 3:
            count, x = int(k), seed
        else:
            count = max(1, min(3, lower(e)))
            x = hole
        for _ in range(count):
            x = op, x
        return x

    def head(v):
        nonlocal fuel
        args = []
        while True:
            fuel -= 1
            if fuel < 0 or v == hole or not small(v, 500):
                raise Unknown
            if type(v) == int:
                return v, args
            if lam(v):
                if not args:
                    return v, []
                v = replace(v[0], args.pop())
            elif app(v):
                args.append(v[1])
                v = v[0]
            elif num(v):
                v = ((copies(v[1], 1, 0),),)
            elif len(v) == 3:
                v = (copies(v[1], replace(v[2], None, 0, 1), 0),)
            else:
                v = copies(*v[1:])

    fuel = 60
    try:
        for _ in range(2):
            h, _args = head(t)
            if not lam(h):
                return True
            t = h[0]
        while True:
            h, args = head(t)
            if h == 0 and not args:
                return False
            if h != 1 or len(args) != 1:
                return True
            t = args[0]
    except (Unknown, RecursionError):
        return False


def eventual(f):
    """For a known total program. The negative case needs a whole bad residue."""
    value = classify((f, N))
    if value is not None:
        return 'no' if value == BAD else 'yes'
    try:
        ts = tail(f, 8)
        for r, t in enumerate(ts):
            # Note 6. On every odd input, a list with a single binder.
            if (len(ts) == 1 or r % 2) and t == ('r', X, PUSH, N):
                return 'no'
            # R^n A applied to a positive numeral, n >= 2.
            if app(t) and num(t[1]) and t[0] == ('r', X, (((0, 1),),), N):
                return 'no'
        values = [classify(t, 8) for t in ts]
    except (Unknown, RecursionError):
        return 'open'
    if BAD in values or any(obstructed(t) for t, v in zip(ts, values) if v is None):
        return 'no'
    return 'open' if None in values else 'yes'


def generate():
    counts = Counter()
    with open('results/atlas.csv') as src, open('results/numerals.csv', 'w') as out:
        w = csv.writer(out, lineterminator='\n')
        w.writerow(['program', 'always', 'eventually', 'rule', 'input'])
        reader = csv.reader(src)
        next(reader)
        for row in reader:
            bits = row[0]
            if row[1] == 'total':
                f = blc.parse(bits)
                rule, n = strict(f, row[4:])
                if rule in ('direct', 'cycle', 'reduction'):
                    always = later = 'yes'
                else:
                    always = 'open' if rule == 'open' else 'no'
                    later = eventual(f)
            else:
                rule, n = 'partial', ''
                # The 29-bit domain ledger proves each such domain is finite.
                always = 'no'
                rep = tail_representative(blc.parse(bits), row[1])
                if rep is not None:
                    later = eventual(rep)
                else:
                    later = 'no' if len(bits) <= 29 else 'open'
            counts[always, later, rule] += 1
            w.writerow([bits, always, later, rule, n])
    print(counts)


if __name__ == '__main__':
    generate()
