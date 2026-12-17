"""Two inductive calculi for applications of iterated maps. See note 51."""
from arithmetic import M, P, I, KM, R, it
from symbolic import lam, app, replace


def constructor(body):
    """A free parameter a at index 1 may be any lower-level object.

    The rank of each subexpression follows its rightmost leaf. Disallow
    applying a term ending in b to another term ending in b.
    """
    def check(t):
        if t in (0, 1):
            return t
        if not app(t):
            raise ValueError
        g, x = map(check, t)
        if g == x == 0:
            raise ValueError
        return x
    try:
        return check(body) == 0
    except ValueError:
        return False


def right_depth(f):
    """Recognize a growing tower, a fixed constructor, or either as operand."""
    if not (lam(f) and app(f[0]) and f[0][1] in (M, P)):
        return False
    loop = f[0][0]
    if not (app(loop) and app(loop[0])):
        return False
    (count, step), seed = loop
    if count not in (M, P) or not lam(step):
        return False
    # K M is outside the calculus. An update a (lambda b. ...) removes
    # this seed in one step, returning M exactly.
    if seed not in (M, P, I, KM):
        return False
    b = step[0]
    if app(b) and b[0] == 0:
        b = b[1]
    elif seed == KM:
        return False
    if not lam(b):
        return False
    # Both the accumulator and the external M have strictly smaller rank
    # than the newly formed constructor. Neither is identified in the term.
    def label(t):
        if type(t) == int:
            if t > 2:
                raise ValueError
            return min(t, 1)
        if not app(t):
            raise ValueError
        return tuple(map(label, t))
    try:
        return constructor(label(b[0]))
    except ValueError:
        return False


def reversal(f):
    if not lam(f):
        return False
    for count in (M, P):
        for seed in (M, P):
            for arg in (M, P):
                append = ((0, replace(arg, None, shift=1)),)
                top = it(R, seed, count)
                if f[0] == it(append, top, count):
                    return True
                if seed == arg and f[0] == (it(append, (count, R), count), arg):
                    return True
    return False


def reversal_trace(n):
    """Depths in C53 after K M, then the remaining copies, then M.

    Positive indices >= 2 only. Counts from 12 onward carry their residue
    modulo 12. An unverified orbit raises ValueError.
    """
    from functools import lru_cache

    if not 2 <= n < 12:
        raise ValueError(n)

    def pack(k):
        return k if k < 12 else 12 + k % 12

    @lru_cache(None)
    def act(i, k, pair):
        j, l = pair
        if not i:
            return j, pack(l**k if not j else l*k)
        child = (i-1, 1 if i > 1 else n)
        trail = []
        for _ in range(25):
            if len(trail) == k and k < 12:
                return pair
            if pair in trail:
                start = trail.index(pair)
                period = len(trail)-start
                if start <= 12 and 12 % period == 0:
                    return trail[start+(k-start) % period]
                raise ValueError('uncertified cycle')
            trail.append(pair)
            pair = act(*pair, child)
        raise ValueError('long orbit')

    pair = (0, n)
    trace = [0]
    for _ in range(n-1):
        pair = act(n-1, 1, pair)
        trace.append(pair[0])
    trace.append(act(*pair, (0, n))[0])
    return trace
