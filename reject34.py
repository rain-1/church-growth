"""Whole-tail numerical exclusions on arbitrary syntax. See report 295.

A proof implies that every literal Church numeral returned for sufficiently
large input has index zero. None is inconclusive, including any budget stop.
"""
from symbolic import D, I, app, free, lam, replace, small
from tier35 import reduce_pass

# An arbitrary numeral tree in the input, divergence now and on one argument.
NUM = ('number',)
HEAD, DELAY = 'head', 'delay'
RIGID, PADDED = 'rigid', 'padded'


def tree(t, v=0):
    return t == v or app(t) and tree(t[0], v) and tree(t[1], v)


def repeated(t, v):
    """Match v v ... v with at least two copies, left associated."""
    i = 0
    while app(t) and t[1] == v:
        t = t[0]
        i += 1
    return i + 1 if t == v and i else 0


def clock(t, letter=0):
    """Recognize t as a power of letter, returning a uniform lower bound.

    letter is a de Bruijn index. The input numeral is one index higher.
    All non-unit clocks have at least four iterations on our tail.
    """
    many = False
    while app(t) and tree(t[0], letter+1):
        many = True
        t = t[1]
    if t == letter:
        return 4 if many else 1


def layer(t):
    """A possible operator S, its forced multiplicity and layer cost."""
    if not lam(t):
        return
    for s in (t[0], reduce_pass(t[0])):
        body = s
        suffix = []
        while app(body):
            v = body
            copies = 0
            while app(v) and (count := clock(v[0])):
                copies += count
                v = v[1]
            depth = 0
            while lam(v):
                depth += 1
                v = v[0]
            if copies and depth and clock(v, depth):
                if depth % (len(suffix)+1) == 0:
                    return 'layer', t, copies, depth // (len(suffix)+1), False
                # S x = x (K x) (K x) has one fewer initial wrapper.
                if s == ((0, (1,)), (1,)):
                    return 'layer', t, 1, 1, False
            body, arg = body
            suffix.append(arg)


def update(step, seed):
    """Tag an arbitrary positive numeral count (at least four) of updates."""
    if not lam(step):
        return
    b = step[0]
    if lam(b) and not free(b[0]):
        return PADDED, 'unused'

    if seed == I and b == ((0, 0), (((1, 1),),)):
        return PADDED, 'repeated-constant'

    # Feed a constant duplicator U = K D_r, where D_r x = x x ... x.
    if app(b):
        for pos, u in enumerate((b[1], b[0][1] if app(b[0]) else None,
                                 b[1][1] if app(b[1]) else None)):
            if not (lam(u) and lam(u[0]) and repeated(u[0][0], 0)):
                continue
            if tree(seed) and pos == 0 and b == ((0, 0), u):
                return HEAD, 'copy-end'
            if tree(seed) and pos == 1 and b == ((0, u), 0):
                return HEAD, 'copy-middle'
            if (lam(seed) and tree(seed[0], 1) and pos == 2
                    and tree(b[0], 1) and b[1] == (0, u)):
                return DELAY, 'copy-outside'

    if not tree(seed):
        return
    if lam(b):
        args = []
        body = b[0]
        while app(body) and tree(body[1]):
            args.append(body[1])
            body = body[0]
        if body == (1, 1) and (len(args) >= 2 or args and app(args[0])):
            return DELAY, 'saturated-square' if len(args) >= 2 else 'delayed-square'
        if b == ((0, ((1, 1), 0)),):
            return RIGID, 'inside'
        if b == (((0, (1, 0)), 1),):
            return RIGID, 'outside'
    if b == (0, (((1, 1), (0, 0)),)):
        return DELAY, 'payload-square'
    if app(b) and b[0] == (0, 0) and (h := layer(b[1])):
        # Closed operator bodies only. The inner binder shadows the input.
        if not free(b[1]) and h[2]*4 > h[3]:
            return HEAD, 'layer-square'

class Limit(Exception):
    pass


def reject34(f, budget=400):
    """Return one proof label for an eventual bound of zero, or None."""
    if not lam(f):
        return

    def prove(t):
        nonlocal budget
        budget -= 1
        if budget < 0:
            raise Limit
        if tree(t):
            return NUM
        if h := layer(t):
            return h
        if not app(t):
            return
        a, b = t

        # A counted iteration, possibly using a composition power as step.
        count = a
        if app(count) and tree(count[0]):
            step = count[1]
            while app(step) and tree(step[0]):
                step = step[1]
            if step == D:
                if (y := prove((b, b))) and y[0] in (HEAD, DELAY):
                    return HEAD, y[1]
            if lam(step) and not free(step[0]) and step[0] == ((0,),):
                return PADDED, 'zero'
            if u := update(step, b):
                return u

        x = prove(a)
        if x and x[0] in (HEAD, DELAY):
            return HEAD, x[1]
        y = prove(b)
        if x == NUM and y:
            if y[0] == 'layer':
                return (*y[:4], True)
            if y[0] in (HEAD, DELAY):
                return DELAY, y[1]
            if y[0] in (RIGID, 'rigid-power'):
                return 'rigid-power', y[1]
        if x and y:
            if x[0] == "layer" and y[0] == HEAD:
                return y
            if x[0] == RIGID and y == NUM:
                return DELAY, x[1]
            if x[0] == y[0] == 'layer' and x[1] == y[1]:
                if y[2] * (4 if y[4] else 1) > y[3]:
                    return HEAD, 'layer-descent'
        if lam(a):
            if budget <= 0 or not small(t, 180):
                raise Limit
            return prove(replace(a[0], b))

    try:
        v = prove(f[0])
        if v and v[0] in (HEAD, DELAY, RIGID, 'rigid-power', PADDED):
            return v[1]
    except (Limit, RecursionError):
        return
