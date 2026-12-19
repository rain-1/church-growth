"""An odd power of a reversal stack fails the strict reader. See note 101."""

from arithmetic import M, R, Z
from symbolic import app

# 0 means an odd numeral >=3. A positive integer is a lower bound
# on j in X_j^p for a positive odd p. None means no conclusion.


def level(t):
    if t == M:
        return 0
    if not app(t):
        return None
    h, x = t
    count = 0
    while app(h) and level(h[0]) == 0:
        count += 1
        h = h[1]
    if h == R and level(x) == 0:
        return 3**count
    a, b = map(level, t)
    if a == 0:
        return b
    if a is not None and a >= 2 and b == 0:
        return a - 1
    return None


def rejects(f):
    if type(f) != tuple or len(f) != 1:
        return False
    t = f[0]
    if (level(t) or 0) > 0:
        return True
    return app(t) and t[1] == Z and (level(t[0]) or 0) >= 2
