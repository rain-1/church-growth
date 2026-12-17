"""Symbolic beta normalization and size induction for positive Church input."""
from scale import fast
from fractions import Fraction
from functools import lru_cache

from scale import X, ONE, Unknown, add, const, scalar, sub, mul, power, times
import families, orbits

I = (0,)
K = ((1,),)
D = ((0, 0),)
G1 = (((0, D), 0),)



class Split(Exception):
    pass


def numeric(e):
    return ('n', e, None)


def num(t):
    return type(t) == tuple and len(t) == 3 and t[0] == 'n'


def lam(t):
    return type(t) == tuple and len(t) == 1


def app(t):
    return type(t) == tuple and len(t) == 2


def replace(t, x, depth=0, shift=0):
    if type(t) == int:
        if t < depth:
            return t
        if x is None:
            return t + shift
        if t == depth:
            return replace(x, None, 0, depth) if depth else x
        return t - 1
    if len(t) <= 2:
        return tuple(replace(v, x, depth + lam(t), shift) for v in t)
    if num(t):
        return t
    return t[:2] + tuple(replace(v, x, depth, shift) for v in t[2:])


def free(t, d=0):
    if type(t) == int:
        return t == d
    if num(t):
        return False
    return any(free(v, d + lam(t)) for v in (t if len(t) <= 2 else t[2:]))


def small(t, fuel=140):
    todo = [t]
    while todo:
        t = todo.pop()
        fuel -= 1
        if fuel < 0:
            return False
        if type(t) == tuple and not num(t):
            todo.extend(t if len(t) <= 2 else t[2:])
    return True


def choose(e, first, period, residue, minimum=8):
    # Only applied to positive iteration counts.
    k = scalar(e)
    if k is not None:
        return int(k)
    if first <= 1 and period == 1:
        return first
    if e != X or first > minimum or 12 % period:
        raise Unknown
    if period > 1 and residue is None:
        raise Split
    return first + ((residue or 0) - first) % period


def normalize(t, residue=None, minimum=8, power_cycles=False):
    if minimum < 2:
        raise ValueError("n - 1 must be positive")
    fuel = 450

    @lru_cache(None)
    def norm(v):
        nonlocal fuel
        fuel -= 1
        if fuel < 0 or not small(v):
            raise Unknown
        if type(v) == int or num(v):
            return v
        if lam(v):
            body = norm(v[0])
            # Eta here only when the operator is known to be an abstraction.
            if app(body) and body[1] == 0 and lam(body[0]) and not free(body[0]):
                return replace(body[0], I)
            if type(body) == tuple and len(body) == 3 and body[0] == "i" and body[2] == 0:
                return numeric(body[1])
            if lam(body):
                z, k = body[0], 0
                while app(z) and z[0] == 1:
                    k += 1
                    z = z[1]
                if z == 0 and k:
                    return numeric(const(k))
            return (body,)
        if app(v):
            a, b = v
            if lam(a):
                return norm(replace(a[0], b))
            a = norm(a)
            if lam(a):
                return norm(replace(a[0], b))
            if num(a):
                return iterate(a[1], norm(b))
            if type(a) == tuple and len(a) == 3:
                return repeat(a[1], a[2], norm(b))
            if type(a) == tuple and len(a) == 4 and a[2] == K and a[1] == X:
                return ("r", sub(X, ONE), K, a[3])
            return a, norm(b)
        if len(v) == 3:
            return iterate(v[1], norm(v[2]))
        return repeat(v[1], norm(v[2]), norm(v[3]))

    def iterate(e, f):
        if f == I or (lam(f) and not free(f[0])):
            return f
        if type(f) == tuple and len(f) == 4 and f[2] == K and f[1] == X:
            return f
        if num(f):
            return numeric(power(f[1], e))
        if type(f) == tuple and len(f) == 3:
            return iterate(mul(e, f[1]), f[2])
        return ('i', e, f)

    def repeat(e, f, x):
        k = scalar(e)
        if k == 0 or f == I:
            return x
        if lam(f) and not free(f[0]):
            return replace(f[0], I)
        if k == 1:
            return norm((f, x))
        if num(f) and num(x):
            # Repeating a numeric operator v ↦ v^m gives v^(m^e).
            return numeric(power(x[1], power(f[1], e)))
        if type(f) == int or app(f):
            return ('r', e, f, x)
        if lam(f) and f == ((1,),):
            return ('r', e, f, x)
        if k is not None and k <= 6:
            for _ in range(int(k)):
                x = norm((f, x))
            return x
        if lam(f) and not small(f, 35):
            return ('r', e, f, x)
        seq = [x]
        for i in range(1, 7):
            if not small(seq[-1], 30):
                break
            y = norm((f, seq[-1]))
            if y in seq:
                j = seq.index(y)
                if power_cycles and e == power(X, X) and (i-j) in (1, 2):
                    # n^n has the parity of n. Its minimum may be much larger.
                    index = choose(X, j, i-j, residue, minimum**minimum)
                else:
                    index = choose(e, j, i-j, residue, minimum)
                return seq[j + (index-j) % (i-j)]
            seq.append(y)
        return ('r', e, f, x)

    try:
        return norm(t)
    finally:
        norm.cache_clear()


# Every summary contains bits and a map from free indices to
# (occurrence count, sum of local binder depths).
def combine(a, b):
    out = a[1].copy()
    for i, (k, h) in b[1].items():
        c, d = out.get(i, ((), ()))
        out[i] = add(c, k), add(d, h)
    return add(a[0], b[0], const(2)), out


def bind(a):
    return add(a[0], const(2)), {i-1: (k, add(k, h)) for i, (k, h) in a[1].items() if i}


def var(i):
    return const(i+2), {i: (ONE, ())}


def safe(t, d=0, operator=False):
    if type(t) == int:
        return t != d or not operator
    if num(t):
        return True
    if lam(t):
        return safe(t[0], d+1)
    if app(t):
        return safe(t[0], d, True) and safe(t[1], d)
    return not free(t, d)


def neutral(t):
    if type(t) == int:
        return True
    if app(t):
        return neutral(t[0])
    if len(t) == 4:
        f, x = t[2:]
        return neutral(f) or (neutral(x) and lam(f) and neutral(f[0]))
    return False


def recurrence(e, body, seed):
    bits, refs = body
    k0, h = refs.get(0, ((), ()))
    k = scalar(k0)
    if k is None or k < 1 or k > 500:
        raise Unknown
    outer = {i-1: val for i, val in refs.items() if i}
    base = sub(bits, add(times(k0, 2), h, *(v[0] for v in outer.values())))
    if k == 1:
        p, g, j = ONE, e, times(mul(e, sub(e, ONE)), Fraction(1, 2))
    else:
        p = power(k0, e)
        g = times(sub(p, ONE), Fraction(1, k-1))
        j = times(sub(times(mul(e, p), Fraction(1, k)), g), Fraction(1, k-1))
    u = times(mul(e, p), Fraction(1, k))
    def solve(a, b, c, d):
        return add(mul(p, a), mul(g, b), mul(h, add(mul(u, c), mul(j, d))))
    out = {}
    for i in outer.keys() | seed[1].keys():
        c, d = seed[1].get(i, ((), ()))
        a, b = outer.get(i, ((), ()))
        out[i] = add(mul(p, c), mul(g, a)), solve(d, b, c, a)
    return solve(seed[0], base, add(*(v[0] for v in seed[1].values())),
                 add(*(v[0] for v in outer.values()))), out


def size(t):
    if type(t) == int:
        return var(t)
    if lam(t):
        return bind(size(t[0]))
    if app(t):
        if not neutral(t[0]):
            raise Unknown
        return combine(size(t[0]), size(t[1]))
    if num(t):
        return add(times(t[1], 5), const(6)), {}
    if len(t) == 3:
        return bind(size(('r', t[1], replace(t[2], None, 0, 1), 0)))
    _, e, f, x = t
    if e == X and x == numeric(X):
        if f in (D, families.ETA_SQUARE):
            return add(times(fast(1), 5), const(6)), {}
        if f == G1:
            return add(times(fast(3), 5), const(6)), {}
        if f == families.PUSH:
            return fast(2), {}
        if f == orbits.THREAD:
            return sub(mul(add(const(10),times(X, 9)), power(const(2), sub(X,ONE))), const(2)), {}
    if e == X and lam(f) and f[0] == ((0,0),1) and x == numeric(X):
        # Note 12. Each later step duplicates the old argument and appends q.
        p = power(X,X)
        copies = power(const(2), sub(X,const(2)))
        return (sub(mul(add(times(p,9),const(14)),copies),const(6)),
                {0: (sub(mul(add(times(p,2),const(2)),copies),ONE),mul(p,copies))})
    if lam(f) and lam(f[0]) and type(x) == int:
        b = f[0][0]
        if b == (1, (0,0)):
            return add(const(x+5),times(power(const(2), e),4)), {x:(ONE,ONE)}
        if b == (1,1):
            # H x = K (x x) is idempotent.
            return size(((x+1,x+1),))
        if app(b) and b[0] == 1 and not free(b[1], 1) and not free(b[1]):
            # S x = K (x A). Second layer exposes x A under
            # a single binder again, since (K (x A)) A → x A.
            return size(((x+1, replace(b[1], I, 1)),))
    if neutral(f):
        body = combine(size(replace(f, None, 0, 1)), var(0))
    elif lam(f) and (safe(f[0]) or (neutral(x) and neutral(f[0])
                                    and plain(f[0]))):
        body = size(f[0])
    else:
        raise Unknown
    return recurrence(e, body, size(x))


def plain(t):
    return type(t) == int or num(t) or (len(t) <= 2 and all(map(plain, t)))


def formula(t, residue=None):
    s, refs = size(normalize((t, numeric(X)), residue))
    if refs:
        raise AssertionError
    return s
