"""Synchronized self-application and pending argument bounds. Note 232."""
from collections import Counter
from functools import lru_cache

from levels41 import factor
from negative42 import observe
from proof37 import homogeneous
from symbolic import D, I, K, app, free, lam, replace
from tier35 import simplify

ZERO = (I,)
ONE = (((1, 0),),)
PROBE = (((0, (1,)), 1),)
ZIP = (((0, 0), (2,)),)


def numeral(t):
    # The one-variable expansion of a positive numeral reduces by beta.
    return (t == ONE or homogeneous(t) or
            (lam(t) and app(t[0]) and t[0][1] == 0 and homogeneous(t[0][0], 1)))


def k_seed(t):
    return lam(t) and homogeneous(t[0], 1)


def powered(t, head):
    counts = []
    while app(t) and homogeneous(t[0]):
        counts.append(t[0])
        t = t[1]
    if t == head and counts:
        return Counter(counts)


def stage(t, step):
    v = factor(t)
    return bool(v and v[1] == step and homogeneous(v[2]))


def q_copies(step):
    """Recognize b^[r] a and its expansion under one extra binder."""
    if not lam(step):
        return
    u = step[0]
    if lam(u) and app(u[0]) and u[0][1] == 0 and not free(u[0][0]):
        u = replace(u[0][0], I)
    r = 0
    while app(u) and u[0] == 0:
        u = u[1]
        r += 1
    if u == 1 and r:
        return r


def odd_failure(t):
    # At input three all homogeneous counts are odd and at least three.
    if not app(t) or not homogeneous(t[1]):
        return
    v = t[0]
    while app(v) and homogeneous(v[0]):
        v = v[1]
    p = factor(v)
    if not p or not homogeneous(p[2]):
        return
    u = p[1]
    while app(u) and homogeneous(u[0], 1):
        u = u[1]
    if (r := q_copies(u)) and r % 2 == 0:
        return 'odd-diagonal'


def bounded(t):
    # A numerical diagonal, or one more numerical operand applied to it.
    if not app(t):
        return
    op, v = t
    if powered(op, D) and stage(v, PROBE):
        return 'wrapped-probe'
    if homogeneous(v) and app(op):
        x, y = op
        if stage(x, PROBE) and (y == D or y == x):
            return 'wrapped-probe'
        if powered(y, D) and (p := factor(x)):
            counts, step, seed = p
            if (step == ((0, (2,)),) and homogeneous(seed)
                    and powered(y, D) >= Counter(counts)):
                return 'wrapped-countdown'
        if y == D and (p := factor(x)) and p[1] == ((0, (0, (2,))),) and homogeneous(p[2]):
            return 'double-countdown'
    if (p := factor(op)) and p[1] == ZIP and k_seed(p[2]) and v == op[0]:
        return 'zipped-stacks'
    if v == ((0, (0, 0)),) and (p := factor(op)) and k_seed(p[2]):
        if (r := q_copies(p[1])) and r % 2 == 0:
            return 'paired-diagonal'
    if app(op) and op[0] == v and (p := factor(v)):
        if p[1] == ((0, (0, 1)),) and homogeneous(p[2]) and op[1] == (p[1],):
            return 'even-diagonal'


class Outside(Exception):
    pass


def trace(n, r):
    """Successive self-pairs of X_(n-1), with X_0=K M and X_(i+1) b=b^[r] X_i."""
    if n < 2 or r < 1:
        raise ValueError((n, r))
    cycles = set()

    def pack(k):
        return k if k < 10 else 10 + (k-10) % 60

    @lru_cache(None)
    def act(a, b):
        i, p = a
        j, q = b
        if i == -1:
            if j == -1:
                return -1, pack(q**p)
            if j == 0:
                return b
            return j, pack(p*q)
        if i == 0:
            return -1, pack(n)
        seen = {}
        z = b
        while p >= 10 or len(seen) < p:
            if z in seen:
                start = seen[z]
                period = len(seen)-start
                if p >= 10:
                    if start > 10 or 60 % period:
                        raise Outside
                    cycles.add((start, period))
                target = start + (p-start) % period
                return next(x for x, u in seen.items() if u == target)
            if len(seen) >= 70:
                raise Outside
            seen[z] = len(seen)
            v = (i-1, 1)
            for _ in range(r):
                v = act(z, v)
            z = v
        return z

    xs = [(n-1, 1)]
    for _ in range(r):
        xs.append(act(xs[-1], xs[-1]))
    return xs, cycles


def power_failure(t):
    if not app(t) or t[1] != D:
        return
    p = factor(t[0])
    if not p or p[0] != [0] or p[2] != (1,):
        return
    r = q_copies(p[1])
    # Keep the β-expanded spelling out of this search.
    if not r or r > 12 or lam(p[1][0]):
        return
    for n in range(2, 13):
        try:
            states, _ = trace(n, r)
        except (Outside, RecursionError):
            continue
        if states[-1][0] > 0:
            return n


def allowance(u):
    """Upper bound on extra wrappers above the incoming depth. None declines."""
    if type(u) is int:
        return 0 if u in (0, 2) else None
    if u == ONE or u == ((1, 0),):
        return 0
    if lam(u):
        if free(u[0]):
            return
        d = allowance(replace(u[0], I))
        if d is not None:
            return d+1
    elif app(u):
        p, q = map(allowance, u)
        if p is not None and q is not None:
            return max(p-1, q)


def frame(step):
    # λa b.a (K^s b) E_1 ... E_t where t >= s and t > 0.
    if not lam(step):
        return
    width = 0
    w = step[0]
    while app(w) and w[0] != 1:
        d = allowance(w[1])
        if d is None or d > width:
            return
        width += 1
        w = w[0]
    if not (width and app(w) and w[0] == 1):
        return
    shift, w = 0, w[1]
    while lam(w) and not free(w[0]):
        shift += 1
        w = replace(w[0], I)
    if w == 0 and shift <= width:
        return shift, width


def unwrap_identity(a):
    while app(a) and homogeneous(a[0]):
        a = a[1]
    return a == I


def staircase(f, b, suffix=False):
    """Apply f to b, optionally with one further positive numerical operand."""
    p = factor(f)
    if not p or (suffix and b == ZERO):
        return
    counts, step, seed = p
    if step == ((1, (1,)),):
        q = powered(seed, D)
        if q and ((q >= Counter(counts) and numeral(b))
                  or (q == Counter(counts) and b == ZERO)):
            return 'strip-all'
    profile = frame(step)
    if not profile:
        return
    if b == ZERO:
        if step == (((1, 0), 0),) and powered(seed, K) == Counter(counts):
            return 'strip-all'
        return
    if not (numeral(b) or (suffix and (k_seed(b) or b == I))):
        return
    if numeral(seed) or unwrap_identity(seed) or powered(seed, D):
        return 'bounded-suffix'
    shift, width = profile
    if width > shift and (q := powered(seed, K)) and q <= Counter(counts):
        return 'bounded-suffix'
    if seed == (ZERO,):
        # K^2 I takes two inputs before I appears. At least one more
        # input of positive-root type remains after these.
        if numeral(b):
            return 'bounded-suffix'
    while app(seed) and homogeneous(seed[0]):
        seed = seed[1]
    if lam(seed) and frame(seed[0]):
        return 'nested-suffix'


def classify(t):
    if not app(t):
        return
    if rule := bounded(t):
        return rule
    f, b = t
    if u := staircase(f, b):
        return u
    if numeral(b):
        if app(f) and (u := staircase(f[0], f[1], True)):
            return u
        # Iterate a loop that acts on any positive numeral.
        while app(f) and homogeneous(f[0]):
            f = f[1]
            if u := staircase(f, 0):
                return u


def prove(t):
    for f in dict.fromkeys((simplify(t), t)):
        if not lam(f):
            continue
        if failure := odd_failure(f[0]):
            return 'no', failure, 3
        if n := power_failure(f[0]):
            return 'no', 'diagonal-orbit', n
        if rule := classify(f[0]):
            if all(type(observe(t, i, budget=4096)) is int for i in (0, 1)):
                return 'yes', rule
