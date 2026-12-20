"""Two iterators, one depth budget. See report 110."""

from arithmetic import KM, I, K, M, it
from levels38 import descends
from levels41 import factor
from proof37 import homogeneous
from symbolic import app, free, lam, replace, small
from tier35 import reduce_pass


class Outside(Exception):
    pass


def drop(t):
    # At variable depth h>0 give 1 to exactly h, 0 to <h and -1
    # to an upper bound h without strictness. Depth zero is absorbing.
    if t == 0:
        return 1
    if homogeneous(t, 1):
        return 0
    if not app(t):
        raise Outside
    x, y = map(drop, t)
    if x == 1 or y == 0:
        return 0
    if homogeneous(t[0], 1):
        return y
    return -1


def start(t):
    # Can the first consumption of a bare tower builder produce
    # a block of depth at most n?
    if homogeneous(t, 1):
        return True
    if not app(t):
        return False
    if t[0] == 0:
        return bool(homogeneous(t[1], 1))
    return start(t[0]) and start(t[1])


def ranked(g):
    if not lam(g):
        return False
    t = g[0]
    while app(t) and homogeneous(t[0], 1):
        t = t[1]
    return lam(t) and descends(t[0])


def undo(g):
    # g's body is open over the previous state (0) and M (1).
    if not lam(g):
        return False
    t = (g[0], I)
    for _ in range(12):
        if t == 0:
            return True
        t = reduce_pass(t)
        if not small(t):
            return False
    return False


def drains(t, extra):
    tower = factor(t)
    if not tower:
        return
    counts, step, seed = tower
    inside = factor(seed)
    if inside and inside[0] == [M] and homogeneous(inside[2]):
        op = (inside[1],)
        if step == (0, I) and counts == [M]:
            if undo(op):
                return "inverse"
            if op == ((((2, 1),),),) and not extra:
                return "delay"
        if ranked(op) and drop(step) == 0:
            return "rank"
    if app(seed) and seed[0] == M and extra and ranked(seed[1]) and start(step) and drop(step) == 0:
        return "partial"


def decide(f):
    if not lam(f):
        return
    t = f[0]
    extra = 0
    while app(t):
        try:
            if rule := drains(t, extra) or other(t) or bounded(t, extra):
                return rule
        except Outside:
            pass
        if not homogeneous(t[1]):
            break
        extra += 1
        t = t[0]


def weight(t):
    # For b = K^j N, (c, flag) means at most j+c unused binders
    # over a numeral, with I also possible when flag is set.
    if t in (0, 2):
        return 0, False
    if t == I:
        return 0, True
    if lam(t) and not free(t[0]):
        c, flag = weight(replace(t[0], I))
        if not flag:
            return c + 1, False
    if app(t):
        a, b = t
        d, maybe = weight(b)
        if a == 1:
            if not maybe:
                return d, False
        elif app(a) and a[1] == 1:
            c, flag = weight(a[0])
            if not flag and not maybe:
                return max(c - 2, d), False
        else:
            c, _ = weight(a)
            return max(c - 1, d), maybe
    raise Outside


def other(t):
    tower = factor(t)
    if not tower:
        return
    _, step, seed = tower
    if step == (0, 0):
        if app(seed) and homogeneous(seed[0]) and seed[1] == ((((1, 0), 2),),):
            return "append"
        if seed == it((((0, K), 0),), M):
            return "strip"
    if homogeneous(seed) and app(step) and step[1] == I and app(step[0]):
        c, comb = step[0]
        if homogeneous(c) and comb in [(((b,),),) for b in [(1, (2, 0)), (2, (1, 0))]]:
            return "compose"


def bounded(t, extra):
    if not app(t) or not homogeneous(t[1]):
        return
    tower = factor(t[0])
    if not tower:
        return
    _, step, seed = tower
    if not lam(step) or not (homogeneous(seed) or seed in (I, KM)):
        return
    if extra and homogeneous(seed) and step[0] == ((1, 0), (1, (1,))):
        return "wave"
    if weight(step[0]) == (0, False):
        return "weight"
