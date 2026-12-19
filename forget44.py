"""A wildcard invariant for the rigid numeral reader. See report 96."""

from functools import cache

import atlas

F, Z, HOLE = -1, -2, -3


class Inconclusive(Exception):
    pass


def prove(f, n, steps=96):
    # All arguments at machine boundaries are closed except for rigid names.
    # Intern syntax so that even a large unchanged subtree compares in O(1).
    nodes = []
    ids = {}

    def node(t):
        if type(t) == int:
            return t
        if t not in ids:
            if len(nodes) == 12000:
                raise Inconclusive
            ids[t] = 128 + len(nodes)
            nodes.append(t)
        return ids[t]

    def load(t):
        return t if type(t) == int else node(tuple(map(load, t)))

    @cache
    def sub(i, x, d=0):
        if i < 128:
            return x if i == d else i - (i > d)
        t = nodes[i - 128]
        if len(t) == 1:
            return node((sub(t[0], x, d + 1),))
        return node((sub(t[0], x, d), sub(t[1], x, d)))

    @cache
    def common(a, b):
        if a == b:
            return a
        if min(a, b) < 128:
            return HOLE
        u, v = nodes[a - 128], nodes[b - 128]
        if len(u) != len(v):
            return HOLE
        return node(tuple(map(common, u, v)))

    def step(state, suffix=False):
        d, q, args = state
        while q >= 128 and len(nodes[q - 128]) == 2:
            q, x = nodes[q - 128]
            args = (x,) + args
            if len(args) > 180:
                raise Inconclusive
        if suffix and (not args or q < 128):
            raise Inconclusive
        if q == HOLE:
            raise Inconclusive
        if q < 128:
            if q == F and len(args) == 1 and d == 2:
                return d, args[0], ()
            return q == Z and not args and d == 2
        body = nodes[q - 128][0]
        if args:
            return d, sub(body, args[0]), args[1:]
        if d < 2:
            return d + 1, sub(body, F - d), ()
        return False

    def join(a, b):
        d, q, x = a
        e, r, y = b
        # Drop the unmatched suffix on growth, with a separate floor check.
        if d != e or len(x) > len(y):
            raise Inconclusive
        return d, common(q, r), tuple(map(common, x, y))

    def certify(old, new, length):
        guess = join(old, new)
        for _ in range(5):
            if guess[1] == HOLE:
                return False
            v = guess
            growing = len(new[2]) > len(old[2])
            for _ in range(length):
                # If an arbitrary suffix is present, never inspect emptiness
                # or arity. Every move must use only matched arguments.
                v = step(v, growing)
                if type(v) == bool:
                    return False
            if len(v[2]) != len(new[2]):
                return False
            weaker = join(guess, v)
            if weaker == guess:
                return True
            guess = weaker
        return False

    try:
        if max_index(f) >= 128:
            raise Inconclusive
        v = 0, load(f), (load(atlas.numeral(n)),)
        hist = []
        for i in range(steps):
            if i < 32 or i % 8 == 0:
                for j in range(i - 1, max(-1, i - 17), -1):
                    old = hist[j]
                    if old[0] != v[0] or len(old[2]) > len(v[2]):
                        continue
                    try:
                        if certify(old, v, i - j):
                            return "forget"
                    except Inconclusive:
                        pass
            hist.append(v)
            v = step(v)
            if type(v) == bool:
                return None if v else "rigid"
    except (Inconclusive, RecursionError):
        pass
    finally:
        sub.cache_clear()
        common.cache_clear()


def max_index(t):
    if type(t) == int:
        return t
    return max(map(max_index, t))
