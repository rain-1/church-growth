"""Erased arguments as a resource for normalizing unseeded iterators.

See reports/661-first.md. The proof checker does not consult the frontier.
"""
from families import app, lam, number
from positive import free
from tier35 import simplify

IDENTITY = (0,)
DUP = ((0, 0),)


def spine(t):
    args = []
    while app(t):
        t, a = t
        args.append(a)
    return t, args[::-1]


def rule(t):
    """Recognize a passive template or a short reduction to one."""
    if free(t):
        return None
    t = simplify(t)
    if not lam(t):
        return None
    body = t[0]
    m = 0
    while lam(body):
        body = body[0]
        m += 1
    if not app(body) or not number(body[0], m):
        return None

    # S x b1 ... bd z = E. Indices of b1 and x are d and d+1.
    e = body[1]
    d = -2
    while lam(e):
        e = e[0]
        d += 1
    if d < 1:
        return None
    x = d + 1
    m += d + 2
    if e == (d, (x, x)):
        return 'delayed-square'
    if e == ((x, x), d):
        return 'delayed-tail'

    def passive(u, shift=0):
        # At time zero x=q is neutral. Later x erases d arguments.
        if u in (x + shift, shift, IDENTITY, DUP) or number(u, m + shift):
            return True
        if lam(u):
            return passive(u[0], shift + 1)
        h, args = spine(u)
        return (h == x + shift and len(args) <= d
                and all(passive(a, shift) for a in args))

    head, args = spine(e)
    if head == x:
        if all(map(passive, args)):
            return 'neutral-template' if len(args) > d else 'padding'
        if d == 1 and len(args) == 2 and args[0] == (0, 0) and args[1] in (x, IDENTITY):
            return 'discarded-square'
    if head == 0 and len(args) == 1:
        h, inner = spine(args[0])
        if (h == x and len(inner) == d + 1 and all(map(passive, inner[:-1]))
                and (inner[-1] == IDENTITY or (d == 1 and inner[-1] == x))):
            return 'return-payload'
    if app(e) and number(e[0], m):
        h, inner = spine(e[1])
        if h == x and len(inner) == d and all(map(passive, inner)):
            return 'constant-power'
    return None


def power_bits(n):
    """Exact unshared BLC size of the seventh source at n >= 1."""
    if n < 1:
        raise ValueError("positive input required")
    return (2 * (n + 2) + n**n * (2*n + 2)
            + sum(n**j * (4 + n * (n + 10 + 2*j)) for j in range(n)))


def classify(t):
    return 'primitive' if rule(t) else None


if __name__ == '__main__':
    import csv
    from pathlib import Path
    import blc

    with (Path(__file__).parent / 'results/size652/race32.csv').open() as f:
        rows = [r for r in csv.DictReader(f) if len(r['program']) == 30]
    for i, row in enumerate(rows[:18], 1):
        p = blc.parse(row['program'])
        assert blc.encode(simplify(p)) == row['proof_term']
        assert classify(p) == 'primitive'
        print(i, row['program'], rule(p))
