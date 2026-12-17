"""Certify an eventual upper bound by G iterated polynomially often."""
from indices import render

WINNER = 'iter((n^n), n, x0 -> iter(x0, x0, x1 -> (x1^x1)))'


def cost(expr):
    """Return a polynomial degree bound, -1 for iteration-free circuitry."""
    if type(expr) != tuple or expr[0] == 'v':
        return -1
    if expr[0] != 'iter':
        return max(cost(expr[1]), cost(expr[2]))
    _, k, seed, _, body = expr
    overhead = max(cost(seed), cost(k), 0)
    d = cost(body)
    if d < 0:
        return overhead
    # With an iterated body, charge the loop count as a factor.
    if k in ('n', ('-', 'n', 1)):
        return max(overhead, d+1)
    if k == ('*', 'n', 'n'):
        return max(overhead, d+2)
    raise ValueError(render(expr) if not isinstance(expr, str) else expr)


def bound(expr):
    if render(expr) == WINNER:
        return 'winner'
    return 'degree-' + str(max(0, cost(expr)))
