"""Recursive frame grammar for computable numerical records. Report 502."""
from functools import lru_cache
from negative42 import free as open_term
from symbolic import D, app, lam, replace, free, small, numeric

N = numeric("at-least-sixteen")
G = numeric("frame")
R = numeric("long-right")


def split(t):
    args = []
    while app(t):
        t, x = t
        args.append(x)
    return t, tuple(reversed(args))


def join(t, args):
    for x in args:
        t = t, x
    return t


class Stop(Exception):
    pass


def triangular(t):
    """T_c a = a (lambda b. a (K^c b)), c positive. See report 506."""
    if not (lam(t) and app(t[0]) and t[0][0] == 0):
        return False
    f = t[0][1]
    if not (lam(f) and app(f[0]) and f[0][0] == 1):
        return False
    b = f[0][1]
    c = 0
    while lam(b):
        b = b[0]
        c += 1
    return c if c > 0 and b == c else False


def search(t, budget=300, widen=True, clocks=False):
    fuel = budget
    widened = False

    def spend(u):
        nonlocal fuel
        fuel -= 1
        if fuel < 0 or not small(u, 260):
            raise Stop

    @lru_cache(1024)
    def member(u):
        if u in (G, N, R) or (clocks and triangular(u)):
            return True
        if app(u):
            return member(u[0]) and member(u[1])
        if not lam(u):
            return False
        x = u[0]
        if not free(x):
            return member(x)
        r = 0
        while lam(x):
            x = x[0]
            r += 1
        h, args = split(x)
        return h == r and all(member(y) for y in args)

    @lru_cache(1024)
    def norm(u):
        nonlocal widened
        spend(u)
        if lam(u):
            v = norm(u[0])
            h, args = split(v)
            if h == 0 and len(args) >= 4 and all(x == N for x in args):
                return R
            if h == R and args and args[0] == 0 and all(x == N for x in args[1:]):
                return R
            return (v,)
        if not app(u):
            return u
        h, args = split(u)
        if clocks and triangular(h):
            # Preserve the operator for its special action on G or on itself.
            if member(args[0]):
                return norm(join(G, args[1:]))
        if lam(h):
            return norm(join(replace(h[0], args[0]), args[1:]))
        if h == R:
            v = power(norm(args[0]), (N,))
            if v is not None:
                return norm(join(v, args[1:]))
        if h == G:
            xs = tuple(map(norm, args))
            i = 0
            while i < len(xs) and member(xs[i]):
                i += 1
            return join(G, xs[i:])
        if h != N:
            return join(h, map(norm, args))
        f = norm(args[0])
        if clocks and triangular(f) and len(args) >= 2:
            y = norm(args[1])
            if member(y) or (triangular(f) == 1 and y == D):
                return norm(join(G, args[2:]))
        if f in (N, R):
            return norm(join(f, args[1:]))
        if lam(f) and not free(f[0]):
            return norm(join(f, args[1:]))
        if len(args) >= 2 and lam(f):
            y = norm(args[1])
            block = right(f)
            if block is not None and len(args) >= 3:
                v = power(norm((y, args[2])), block)
                if v is not None:
                    return norm(join(v, args[3:]))
            for _ in range(5):
                if widen and member(y):
                    a = norm((f, G))
                    if member(a):
                        widened = True
                        # Peel the last two transitions to expose the outer syntax.
                        return norm(join((f, a), args[2:]))
                z = norm((f, y))
                if y == z:
                    return norm(join(y, args[2:]))
                y = z
        return join(N, (f, *map(norm, args[1:])))

    def right(f):
        if not lam(f[0]):
            return None
        h, args = split(f[0][0])
        if h == 1 and args and args[0] == 0 and all(member(x) for x in args[1:]):
            return args[1:]

    def power(v, block):
        for _ in range(5):
            if v == N and all(x == N for x in block):
                return N
            if member(v) and (_ == 4 or not all(x == N for x in block)):
                return G
            v = norm(join(v, block))

    def neutral_type(t):
        # 0 = unknown, 1 = neutral preserving, 2 = neutral
        if t == 0:
            return 2
        if t == 1:
            return 1
        if not app(t):
            return 0
        a, b = map(neutral_type, t)
        return 2 if a and b and max(a, b) == 2 else 0

    def total(v):
        if member(v):
            return True
        if lam(v):
            return total(v[0])
        h, args = split(v)
        if type(h) is int:
            return all(map(total, args))
        if h == N and 1 <= len(args) <= 2 and lam(args[0]) and all(map(member, args[1:])):
            f = args[0]
            if right(f) is not None:
                return True
            return (len(args) == 1 and lam(f[0])
                    and neutral_type(f[0][0]) == 2)
        return False

    def close(v, d):
        if member(v):
            return "frame"
        if d == 2 and lam(v) and (not free(v[0]) or lam(v[0]) and lam(v[0][0])):
            return "frame-shape"
        if total(v):
            return "frame-closed"
        h, args = split(v)
        if d and h == N and len(args) >= 2:
            f, y, *suffix = args
            states = []
            for _ in range(17):
                if y in states:
                    cycle = states[states.index(y):]
                    if all(close(norm(join(a, suffix)), d - 1) for a in cycle):
                        return "frame-orbit"
                    break
                states.append(y)
                y = norm((f, y))

    try:
        answer = close(norm(t), 2)
    except (Stop, RecursionError):
        answer = None
    finally:
        member.cache_clear()
        norm.cache_clear()
    # If projection into G hid too much structure, retry without it.
    if not answer and widened:
        return search(t, budget, widen=False, clocks=clocks)
    return answer


def prove(b):
    """Require a closed BLC source before replacing its input by N."""
    if open_term(b):
        raise ValueError("expected closed program")
    return search((b, N))


def replay():
    import csv
    from collections import Counter

    import blc
    from ait_replay import output
    from ranges import program

    counts = Counter()
    witnesses = {26462904, 27834063, 27834382}
    with open("results/unrouted/remaining38.csv") as data:
        for row in csv.DictReader(data):
            rank = int(row["rank"])
            assert program(38, rank) == row["program"]
            b = blc.parse(row["program"])
            label = prove(b)
            counts[label] += 1
            if label:
                print(rank, label, row["term"])
            if rank in witnesses:
                assert label and output(b, 2) == 65536
                witnesses.remove(rank)
    assert not witnesses and counts == {
        "frame": 9, "frame-closed": 2, "frame-orbit": 12, None: 932}
    d = ((0, 0),)
    assert not prove((d, d))
    print(counts)


if __name__ == "__main__":
    replay()
