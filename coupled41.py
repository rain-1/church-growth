"""Synthesize a finite induction on offsets in the E tower. Note 140."""

from functools import cache


class Outside(Exception):
    pass


def turn(step, a, b, q, long):
    """First argument is plain E, subsequent inputs are powers.

    None for q means every even exponent at least long.
    """
    x = step(a, b, False)
    path = []
    pos = {}
    while x not in pos:
        pos[x] = len(path)
        path.append(x)
        if q is not None and len(path) == q:
            return x
        if len(path) > 2048:
            raise Outside
        x = step(a, x, True)
    j = pos[x]
    p = len(path) - j
    if q is None:
        if long <= j or 2 % p:
            raise Outside
        q = long
    return path[j + (q - 1 - j) % p]


def finite(q=256, long=65536):
    """An entry describes a pair of finite indices. Refuse circular requests."""
    active = set()

    @cache
    def step(a, b, power):
        if a == 0 or a == b:
            return 0
        if b == 0:
            return a
        key = a, b, power
        if key in active:
            raise Outside
        active.add(key)
        try:
            return turn(step, b - 1, a, None if power else q, long)
        finally:
            active.remove(key)

    return step


def induct(step, base, gap, q=256, long=65536):
    """Discover the dependencies of F(t,t+gap) = 0 for t >= base.

    None is numeral level zero. Other values are offsets relative to t.
    """
    if base < 2 or gap < 1:
        raise Outside
    goals = {}
    proved = set()
    active = set()

    def guess(pair):
        if pair not in goals:
            if len(goals) >= 32 or max(pair) > 2048:
                raise Outside
            u, v = pair
            r = step(base + u, base + v, False)
            if r != step(base + u, base + v, True):
                raise Outside
            goals[pair] = None if r == 0 else r - base
        return goals[pair]

    def read(a, b, power):
        if b is None:
            return a
        if a == b:
            return None
        d = min(a, b)
        if d not in (-1, 0):
            raise Outside
        pair = a - d, b - d
        value = guess(pair)
        # With d=-1 the parameter is smaller. At equal parameter we
        # must actually derive the requested row before using it.
        if d == 0:
            prove(pair)
        return None if value is None else d + value

    def prove(pair):
        if pair in proved:
            return
        if pair in active:
            raise Outside
        active.add(pair)
        u, v = pair
        for r in (q, None):
            if turn(read, v - 1, u, r, long) != guess(pair):
                raise Outside
        proved.add(pair)
        active.remove(pair)

    if guess((0, gap)) is not None:
        raise Outside
    while len(proved) < len(goals):
        prove(next(pair for pair in goals if pair not in proved))
    return goals


@cache
def certificate():
    step = finite()
    # Small columns first to avoid a deep recursive evaluation.
    for i in range(1, 525):
        for j in (1, 2, 3):
            for power in (False, True):
                step(i, j, power)
    for start in range(2, 10):
        try:
            rows = induct(step, start, 512)
            return start, tuple(sorted(rows.items()))
        except Outside:
            pass
    raise Outside
