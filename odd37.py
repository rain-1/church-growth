"""Fixed appender families with no weak head normal form from input 7. Note 303."""
from functools import cache


def app(t):
    return type(t) is tuple and len(t) == 2


def lam(t):
    return type(t) is tuple and len(t) == 1


def numeral(t, d=0):
    """Pure application tree on input at de Bruijn index d."""
    return t == d or app(t) and numeral(t[0], d) and numeral(t[1], d)


def base(t, d=0):
    """Extract the captured tree of T = λa b.b M a, or None."""
    if lam(t) and lam(t[0]):
        body = t[0][0]
        if (app(body) and body[1] == 1 and app(body[0])
                and body[0][0] == 0 and numeral(body[0][1], d+2)):
            def lower(v):
                return 0 if type(v) is int else (lower(v[0]), lower(v[1]))
            return lower(body[0][1])


S = ((0, 0),)


def tower(t):
    """Return (captured numeral tree, lower bound on W height) if recognized."""
    m = base(t)
    if m is not None:
        return m, 0
    if not app(t):
        return
    a, b = t
    child = tower(b)
    if child is None:
        return
    m, j = child
    if base(a) == m:
        return m, j+1
    if app(a) and numeral(a[0]) and base(a[1]) == m:
        return m, j+7
    if a == S or a == b:
        if j == 0:
            return m, 1
        if j == 1:
            return m, 7


def reject(f):
    """A positive label proves divergence by name for all inputs n >= 7."""
    if not lam(f):
        return
    t = f[0]
    while app(t):
        a, b = t
        z = tower(b)
        if z and z[1] >= 2 and (a == b or a == S):
            return 'diagonal'
        u = tower(a)
        if u and u[1] >= 6 and base(b) == u[0]:
            return 'bottom'
        if app(a) and numeral(a[0]):
            step = a[1]
            if step == S and z:
                return 'square'
            if (lam(step) and app(step[0]) and step[0][0] == 0
                    and base(step[0][1], 1) is not None and numeral(b)):
                return 'append'
            z = tower(step)
            if z and z[1] >= 4 and z[0] == b:
                return 'power'
        t = a


def cell(i, j, q, bare):
    """Closed formula on the strips of note 303. Return None off the strips."""
    if q < 5 or q % 2 == 0 or i < 1 or j < 0:
        raise ValueError((i, j, q))
    if j <= 1:
        return i-1
    if i <= 2:
        return j-2
    gap = abs(i-j)
    if gap <= 2*q-3 or gap == 2*q-1:
        return j % 2
    if gap not in (2*q+1, 2*q+3):
        return None
    if j <= 3:
        return j + gap - (2*q+1) if bare else j % 2
    return j-2 if gap == 2*q+1 else j % 2


def check_strips(q, width=12):
    """Compare the formula against the block recursion at finite samples.

    The right operand may be bare or a power. In the latter case check all
    odd counts >= q+2 after the first expansion by following pairs to a cycle.
    """
    @cache
    def product(i, j, bare):
        if i == 0:
            return j
        if j == 0:
            return i-1
        # Expand Y_i V_j = Y_(j-1)^[r] Y_(i-1). The left count
        # r is exactly q when the operand was bare.
        x = product(j-1, i-1, True)

        def pair(x):
            return product(j-1, product(j-1, x, False), False)

        for _ in range((q-1)//2):
            x = pair(x)
        if not bare:
            x = pair(x)
            if pair(x) != x:
                raise ValueError(('nonuniform', i, j, x))
        return x

    checked = 0
    try:
        for i in range(1, width + 2*q+4):
            for j in range(width + 2*q+4):
                if min(i, j) > width:
                    continue
                for bare in (False, True):
                    expected = cell(i, j, q, bare)
                    if expected is not None:
                        if product(i, j, bare) != expected:
                            raise ValueError((q, i, j, bare, expected))
                        checked += 1
        return checked
    finally:
        product.cache_clear()
