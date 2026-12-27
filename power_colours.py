"""Certify a uniform application table for all heights by ordered colours. Note 271."""
from itertools import permutations

from power_demand import Table, N
from symbolic import app


# 0 numeral, 1 or 2 single odd/even level, -1 or -2 a long power.
TAGS = (N, 1, 2, -1, -2)


def colour(t):
    if t == N:
        return N
    return (1 if t > 0 else -1) * (1 if t % 2 else 2)


class Outside(Exception):
    pass


def guess(body, parity):
    """Samples suggest answers. Only verify() can justify the induction."""
    table = Table(body, N, parity)
    table.saturate(5)
    result = {}
    for i in range(1, 6):
        for j in range(-5, 6):
            tag = table.facts.get((i, j))
            if type(tag) is not int:
                raise Outside
            key = colour(i), colour(j)
            if result.setdefault(key, colour(tag)) != colour(tag):
                raise Outside
    return result


def verify(body, parity, rules, order):
    """Check all lower-argument calls, then top arguments by operator colour."""
    if parity not in (0, 1) or tuple(sorted(order)) != (1, 2):
        return False

    def apply(x, y):
        op, top = x
        if op == N:
            return -abs(y[0]), y[1]

        def one(arg):
            code, at_max = arg
            if at_max:
                # The earlier column hypotheses include single actions only.
                if abs(op) not in ready:
                    raise Outside
            elif top and not lower_done:
                raise Outside
            # Every single action gives a level strictly below the maximum.
            out = rules[abs(op), code]
            if out not in TAGS:
                raise Outside
            return out, False

        if op > 0:
            return one(y)
        for _ in range(2 + parity):
            y = one(y)
        if one(one(y)) != y:
            raise Outside
        return y

    def derive(expr):
        if type(expr) is int:
            return env[expr]
        if not app(expr):
            raise Outside
        return apply(derive(expr[0]), derive(expr[1]))

    if set(rules) != {(i, y) for i in (1, 2) for y in TAGS}:
        return False
    # At maximum h, X_i contains X_(i-1), always below h. For odd i
    # this may be the numerical seed. We allow all right-hand colours.
    try:
        ready = set()
        for lower_done in (False, True):
            for i in order:
                for a in ((0, 2) if i == 1 else (1,)):
                    for b in TAGS:
                        if lower_done and b == N:
                            continue
                        env = ((b, lower_done), (a, False), (N, False))
                        if derive(body) != (rules[i, b], False):
                            return False
                if lower_done:
                    ready.add(i)
    except (Outside, IndexError):
        return False
    return True


def discover(body, parity):
    try:
        rules = guess(body, parity)
    except (Outside, ValueError):
        return
    for order in permutations((1, 2)):
        if verify(body, parity, rules, order):
            return rules, order


def builder(r):
    """Body of λa b. (b^[r] a) b a as de Bruijn syntax."""
    if r < 1:
        raise ValueError(r)
    t = 1
    for _ in range(r):
        t = 0, t
    return (t, 0), 1


if __name__ == '__main__':
    proof = discover(builder(2), 1)
    if not proof:
        raise SystemExit('no proof')
    rules, order = proof
    print('Order', order, 'arguments', TAGS)
    for i in order:
        print(i, [rules[i, b] for b in TAGS])
