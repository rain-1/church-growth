"""Finite exponential sums for eventual comparisons. See report 24."""
from functools import lru_cache, cmp_to_key
from fractions import Fraction

FAST = {-4: "towerN", -5: "prevG", -6: "towerNext", -1: "g1", -2: "listBits", -3: "g2"}


FAST.update({-7:"g1^n", -8:"right3", -9:"n^g1", -10:"nextG",
             -11:"left3", -12:"squareSteps", -13:"powerSteps"})
ORDER = (-4,-5,-6,-1,-7,-8,-9,-10,-11,-12,-13,-2,-3)


def fast(i):
    return ((((-i, ONE),), 1),)



class Unknown(Exception):
    pass


# Expression = sorted (monomial, rational coefficient) pairs.
# Monomial = sorted (base, exponent expression) pairs, base 0 means n.
def pack(d):
    if len(d) > 50:
        raise Unknown
    return tuple(sorted((m, c) for m, c in d.items() if c))


def const(v):
    return (((), v),) if v else ()


ONE = const(1)
X = ((((0, ONE),), 1),)


def scalar(v):
    if not v:
        return 0
    if len(v) == 1 and not v[0][0]:
        return v[0][1]


def add(*args):
    d = {}
    for v in args:
        for m, c in v:
            d[m] = d.get(m, 0) + c
    return pack(d)


def times(v, k):
    return tuple((m, c*k) for m, c in v) if k else ()


def sub(a, b):
    return add(a, times(b, -1))


def mul(a, b):
    if scalar(a) is not None:
        return times(b, scalar(a))
    if scalar(b) is not None:
        return times(a, scalar(b))
    out = {}
    for m, c in a:
        for h, d in b:
            z = dict(m)
            for p, e in h:
                z[p] = add(z.get(p, ()), e)
            k = pack(z)
            out[k] = out.get(k, 0) + c*d
    return pack(out)


def power(base, e):
    """Monomial exponentiation, with fixed bases split into primes."""
    if len(base) != 1:
        raise Unknown
    ((m, c),) = base
    if c < 1 or c > 10000 or int(c) != c:
        raise Unknown
    d = {p: mul(x, e) for p, x in m}
    p = 2
    c = int(c)
    while c > 1:
        if c % p:
            p += 1
        else:
            c //= p
            d[p] = add(d.get(p, ()), e)
    factor = 1
    for p in d:
        if p:
            k = dict(d[p]).get((), 0)
            if int(k) != k or abs(k) > 500:
                raise Unknown
            factor *= Fraction(p)**int(k)
            d[p] = sub(d[p], const(k))
    return ((pack(d), factor),)


def sign(x):
    return (x > 0) - (x < 0)


@lru_cache(50000)
def compare_mono(a, b):
    if a == b:
        return 0
    # The special symbols occur only as external factors of scores.
    for p in reversed(ORDER):
        x, y = dict(a).get(p, ()), dict(b).get(p, ())
        if x != y:
            return sign(scalar(x) - scalar(y))
    # Expand log(a/b) in smaller monomials, with log n before constants.
    terms = {}
    for v, s in ((a, 1), (b, -1)):
        for p, e in v:
            if p < 0:
                continue
            for h, c in e:
                row = terms.setdefault(h, {})
                row[p] = row.get(p, 0) + s*c
    for h in sorted(terms, key=cmp_to_key(compare_mono), reverse=True):
        row = terms[h]
        if row.get(0):
            return sign(row[0])
        z = Fraction(1)
        for p, c in row.items():
            if p and c:
                if abs(c) > 100000 or c != int(c):
                    raise Unknown
                z *= Fraction(p)**int(c)
        if z != 1:
            return sign(z - 1)
    raise AssertionError("noncanonical monomials")


def compare(a, b):
    delta = sub(a, b)
    if not delta:
        return 0
    key = cmp_to_key(compare_mono)
    return sign(max(delta, key=lambda t: key(t[0]))[1])


def fmt(v):
    if not v:
        return "0"
    result = ""
    for m in sorted(dict(v), key=cmp_to_key(compare_mono), reverse=True):
        c = dict(v)[m]
        parts = [] if m and abs(c) == 1 else [str(abs(c))]
        for p, e in m:
            v0 = FAST.get(p, str(p) if p else "n")
            if e != ONE:
                q = fmt(e)
                v0 += "^" + (q if q.isalnum() else "("+q+")")
            parts.append(v0)
        result += (" - " if result and c < 0 else " + " if result else "-" if c < 0 else "") + "*".join(parts)
    return result


def evaluate(v, n):
    total = 0
    for m, c in v:
        for p, e in m:
            if p < 0:
                raise Unknown
            k = evaluate(e, n)
            if k < 0 or k > 20000 or k != int(k):
                raise Unknown
            c *= (p or n)**int(k)
        total += c
    return total
