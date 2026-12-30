"""Synthesize orbit laws with matched reversal counters. Report 510."""
import math
from functools import lru_cache

from symbolic import app, lam, small, replace, free, numeric, num, I, D
from negative42 import free as open_term
from transport504 import split
from shortlist35 import literal

R = (((0, 1),),)
N = numeric("n")
J = numeric("j")
U = numeric("?")
INF = numeric("bottom")


class Stop(Exception):
    pass


class Split(Exception):
    pass


def number(t):
    return num(t) and t != INF


def arith(op, a, b):
    if U in (a, b) or len(a[1]) + len(b[1]) > 50:
        return U
    return numeric("(" + a[1] + op + b[1] + ")")


def forget(t):
    if number(t):
        return U
    if lam(t) or app(t):
        return tuple(map(forget, t))
    return t


def omega(t):
    # lambda x. K^i (x x) as an operator.
    if not lam(t):
        return False
    i = 0
    b = t[0]
    while lam(b):
        i += 1
        b = b[0]
    return b == (i, i)


def reversal(t):
    return app(t) and number(t[0]) and t[1] == R


def safe_abs(t):
    return lam(t) or number(t) or (app(t) and number(t[0])) or (app(t) and reversal(t[0]))


def wrap(i, term):
    for _ in range(i):
        term = (term,)
    return term


def reload(step, seed, residue, mod):
    """Match F y = y L1 ... Lp (K^d y), seed = K^i (N F)."""
    if not lam(step):
        return
    head, args = split(step[0])
    if head != 0 or len(args) < 2:
        return
    letters, y = args[:-1], args[-1]
    if not all(x in (N, I) for x in letters):
        return
    d = 0
    while lam(y):
        d += 1
        y = y[0]
    if d == 0 or y != d:
        return
    i = 0
    while lam(seed):
        i += 1
        seed = seed[0]
    p = len(letters)
    size = p + d + 1
    if seed != (N, step) or i >= size or size > 12:
        return
    if mod % size:
        raise Split(size)
    h = residue * d % size
    turns = 1
    start = i
    for used in range(1, size + 1):
        if i < p and h >= p - i:
            # Switch to an ordinary letter orbit.
            left = turns * residue - used
            return wrap((h + i - p + d * left) % size, letters[i])
        if i == p:
            turns += 1
        i = (i + d) % size
        if i == start:
            if turns > 1:
                return INF
            return wrap((start + h) % size, seed)
    raise AssertionError("finite rotation")


def run(b, residue, mod, budget=600, widen=False, *, counters=True):
    fuel = budget

    def grow(step, y):
        if not lam(y):
            return False
        t = y[0]
        if not (app(t) and t[0] == 0):
            return False
        while app(t) and t[0] == 0:
            t = t[1]
        if t != 0:
            return False
        # P_j x = x^j x on a fresh count. Disable nested orbit trials.
        base = ((J, 0), 0)
        z = norm((step, (base,)), 0)
        if not lam(z):
            return False
        t = z[0]
        if not (app(t) and t[0] == 0):
            return False
        while app(t) and t[0] == 0:
            t = t[1]
        return t == base

    def orbit(count, step, y, depth):
        seen, vals = {}, []
        for i in range(13):
            if widen and i >= 2:
                y = forget(y)
            if counters and count == N and i < 8 and grow(step, y):
                return (((U, 0), 0),)
            if y in seen:
                j = seen[y]
                d = i - j
                if d > 1:
                    if count != N:
                        return
                    if mod % d:
                        raise Split(d)
                return vals[j + (residue-j) % d]
            seen[y] = i
            vals.append(y)
            y = norm((step, y), depth-1)

    @lru_cache(maxsize=1024)
    def norm(t, depth):
        nonlocal fuel
        fuel -= 1
        if fuel < 0 or not small(t, 130):
            raise Stop
        if lam(t):
            y = norm(t[0], depth)
            if y == INF:
                return INF
            if (app(y) and y[1] == 0 and not free(y[0]) and safe_abs(y[0])):
                return replace(y[0], I)
            # lambda f. N (M f) multiplies the counts
            if (app(y) and number(y[0]) and app(y[1]) and
                    number(y[1][0]) and y[1][1] == 0):
                return arith("*", y[0], y[1][0])
            return (y,)
        if not app(t):
            return t
        f,x = t
        if f == x and omega(f):
            return INF
        if lam(f):
            return norm(replace(f[0],x),depth)
        f = norm(f,depth)
        if f == INF:
            return INF
        if lam(f):
            return norm((f,x),depth)
        x = norm(x,depth)
        if number(f):
            if number(x):
                return arith("^", x, f)
            if x == INF or (lam(x) and (x == I or not free(x[0]))):
                return x
            if app(x) and number(x[0]):
                return norm((arith("*",f,x[0]),x[1]),depth)
        if reversal(f):
            if reversal_head(x):
                return (arith("+",f[0],x[0][0]),R),x[1]
        if reversal_head(f):
            if counters and reversal_head(x) and f[0] == x[0] and f[0][0] != U:
                return norm((f[1],x[1]),depth)
            if x == R:
                return f
            if x == INF:
                return INF
            if lam(x) and not free(x[0]):
                return replace(x[0],I)
        if app(f) and number(f[0]):
            q,t = f
            if counters and q == N:
                z = reload(t,x,residue,mod)
                if z is not None:
                    return z
            if lam(t) and lam(t[0]):
                v = t[0][0]
                if app(v) and v[0] == 1 and not free(v[1],1):
                    op = (replace(v[1],I,1),)
                    return norm(((replace(x,None,0,1),((q,replace(op,None,0,1)),0)),),depth)
            if number(t) and number(x):
                return U
            if t == D and number(x):
                return U
            if lam(t) and app(t[0]) and t[0][0] == 0 and number(t[0][1]):
                if number(x) or (lam(x) and app(x[0]) and x[0][0]==0 and number(x[0][1])):
                    return U
            if depth and t != R:
                result = orbit(q,t,x,depth)
                if result is not None:
                    return result
        return f,x

    try:
        return norm((b,N),3)
    finally:
        norm.cache_clear()


def reversal_head(t):
    return app(t) and reversal(t[0])


def closed(t):
    return not num(t) and (not (lam(t) or app(t)) or all(map(closed,t)))


def classify(t):
    if number(t):
        return "numeral" if t == U else t[1]
    if t == INF:
        return "bottom"
    if closed(t):
        k = literal(t)
        return "miss" if k is None else str(k)
    if lam(t):
        h,xs = split(t[0])
        if h == 0 or (number(h) and len(xs) == 2 and xs[0] == 0):
            return "miss"
        if number(t[0]) or (lam(t[0]) and lam(t[0][0])):
            return "miss"
        if not free(t[0]):
            return "at-most-zero"
    if reversal_head(t):
        return "miss"


def analyze(b, widen=False, *, counters=True):
    def go(r,m):
        try:
            t = run(b,r,m,widen=widen,counters=counters)
            label = classify(t)
            if label is None:
                raise Stop
            return [(r,m,label)]
        except Split as exc:
            d = math.lcm(m,exc.args[0])
            if d > 12:
                raise Stop
            return [z for s in range(r,d,m) for z in go(s,d)]
    try:
        return go(0,1)
    except (Stop,RecursionError):
        return None


def prove(b):
    """An accepted source has a computably bounded record. Cutoff 32."""
    if open_term(b):
        raise ValueError("expected closed program")
    for w in (False,True):
        if analyze(b,w):
            return "orbit-wide" if w else "orbit"


def replay():
    import csv
    from collections import Counter
    from pathlib import Path

    import blc
    import ranges

    hits = Counter()
    path = Path(__file__).parent / "results/round501/open38.csv"
    with path.open() as f:
        for r in csv.DictReader(f):
            b = blc.parse(r["program"])
            if w := prove(b):
                assert ranges.program(38, int(r["rank"])) == r["program"]
                print(r["rank"], r["term"], w, analyze(b, w == "orbit-wide"))
                hits[w] += 1
    assert hits == {"orbit": 21, "orbit-wide": 1}
    print(hits)


if __name__ == "__main__":
    replay()
