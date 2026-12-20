"""Compressed argument runs for binary tower steps. See report 115."""

from levels41 import factor, height
from proof37 import homogeneous
from symbolic import I, app, lam


def copies(step):
    # After removing the state binder, look for λa b.a X b ... b.
    if not (lam(step) and lam(step[0])):
        return 0
    t = step[0][0]
    r = 0
    while app(t) and t[1] == 0:
        t = t[0]
        r += 1
    return r if t == (1, 2) else 0


def decide(f):
    if not lam(f):
        return
    t = f[0]
    while app(t):
        # Additional arguments cannot repair divergence in operator position.
        head, last = t
        if app(head) and homogeneous(last) and (v := factor(head[0])):
            counts, step, seed = v
            r = copies(step)
            first = head[1]
            if r >= 2 and homogeneous(seed) and (first == I or homogeneous(first)):
                # I removes one level before the numerical call.
                target = (4 if r == 2 else 3) + int(first == I)
                for n in range(2, target + 1):
                    if height(counts, n, 6, 1) >= target:
                        return n, (r, target)
        t = t[0]
