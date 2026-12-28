"""Finite-index Buchholz terms with iterated branches. Report 352.

Represent D_i(a) as (i, a) where a is a tuple of principals.
Python tuple order is the lexicographic term order.
"""
from functools import lru_cache

ONE = (0, ())


def diagonal(i):
    """D_0 D_i 0, cofinal at psi_0(Omega_omega) for i >= 1."""
    if type(i) is not int or i < 1:
        raise ValueError("positive finite index required")
    return ((0, ((i, ()),)),)


@lru_cache(maxsize=16384)
def support(i, a):
    """Maximum of G_i(a), None for the empty set."""
    found = []
    for v, b in a:
        if v >= i:
            found.append(b)
            g = support(i, b)
            if g is not None:
                found.append(g)
    return max(found, default=None)


@lru_cache(maxsize=16384)
def ot(a):
    if any(p < q for p, q in zip(a, a[1:])):
        return False
    for v, b in a:
        if type(v) is not int or v < 0 or not ot(b):
            return False
        g = support(v, b)
        if g is not None and g >= b:
            return False
    return True


def path(a):
    """Decompose a nonempty sum into waiting summands and the right path."""
    while a:
        v, b = a[-1]
        yield a[:-1], v
        a = b


def rebuild(frames, children):
    for waiting, v in reversed(frames):
        children = waiting + ((v, children),)
    return children


def step(a, x):
    """A predecessor or the x-th branch. The first nested seed is one."""
    if not (a and type(x) is int and x >= 2 and ot(a) and a[0][0] == 0):
        raise ValueError("need a nonempty countable OT and x >= 2")
    frames = list(path(a))
    pre, leaf = frames.pop()
    if not frames:
        b = pre
    elif leaf == 0:
        siblings, v = frames.pop()
        b = rebuild(frames, siblings + ((v, pre),) * x)
    else:
        u = leaf - 1
        j = max(i for i, (_, v) in enumerate(frames) if v <= u)

        def context(z):
            return rebuild(frames[j+1:], pre + (z,))

        z = ONE
        for _ in range(x):
            z = (u, context(z))
        b = rebuild(frames[:j+1], context(z))
    if not (ot(b) and b < a):
        raise ValueError("branch outside OT or descent failed")
    return b
