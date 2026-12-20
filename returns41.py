"""Induction for three clocks and two ways to duplicate a probe."""

from arithmetic import KM, K, M, R, Z
from balance41 import same, split
from proof37 import homogeneous
from symbolic import app, lam, small
from tier35 import reduce_pass


def dominates(counts, base):
    # Replacing a subtree by a parent at n>=2 at least doubles its index.
    def contains(t):
        return t == base or (app(t) and any(map(contains, t)))

    return homogeneous(base) and any(map(contains, counts))


def finish(x, args):
    for a in args:
        x = (x, a)
    for _ in range(10):
        if x == Z or homogeneous(x):
            return True
        if not small(x, 120):
            break
        x = reduce_pass(x)
    return False


def counters(counts, y, seed, args):
    # y = X a_1 ... a_r
    seq = []
    while app(y):
        seq.insert(0, y[1])
        y = y[0]
    if y != 0 or not seq:
        return
    # A surplus of at least two. The effective count and seed agree
    # in parity for every n if the run length is odd.
    if (
        all(t == K for t in seq)
        and dominates(counts, seed)
        and len(seq) % 2
        and (len(seq) > 1 or counts != [seed])
        and finish(K, args)
    ):
        return "surplus"
    if (
        app(seed)
        and seed[1] == K
        and dominates(counts, seed[0])
        and (len(seq) > 1 or counts != [seed[0]] or args)
        and all(homogeneous(a, 1) for a in seq)
        and all(map(homogeneous, args))
    ):
        return "consume"


def diagonal(y, seed, args):
    if y != R[0] or not args:
        return
    # X_h a = a X_(h-1), with the diagonal of X_(h-1) known.
    x = 1
    value = (args[0], x)

    def sub(t):
        if t == (x, x):
            return (seed, seed)
        if app(t):
            return tuple(map(sub, t))
        return t

    for _ in range(6):
        if not small(value, 100):
            break
        if same(value, (K, (x, x))) and finish((K, (seed, seed)), args[1:]):
            return "mirror"
        u = sub(value)
        if u != value and finish(u, args[1:]):
            return "mirror"
        value = reduce_pass(value)


def towers(g):
    if not lam(g):
        return
    for (counts, y, seed), args in split(g[0]):
        if rule := counters(counts, y, seed, args) or diagonal(y, seed, args):
            yield rule, 2
        # Iterating X -> M X raises an operator to power n^h.
        if (
            y == (1, 0)
            and len(args) >= 2
            and all(map(homogeneous, args))
            and lam(seed)
            and lam(seed[0])
        ):
            v = seed[0][0]
            r = 0
            while app(v) and v[1] == 1:
                r += 1
                v = v[0]
            if v == 0 and r and r % 2 == 0:
                yield "copies", 2
        # Run length and height must agree on odd inputs.
        op = ((1, ((0, 1),)),)
        if (
            counts == [seed]
            and app(y)
            and y[0] == ((0, op), 0)
            and homogeneous(y[1], 1)
            and all(map(homogeneous, args))
        ):
            yield "runs", 2
        if seed != KM or not args or not all(map(homogeneous, args)):
            continue
        if y == (((0, (0, 1)), K),) and counts == [M]:
            yield "peel", 2
        if y == (((0, 1), (0, K)),):
            yield "neighbours", 4


def history(g):
    if lam(g):
        for (_, y, seed), args in split(g[0]):
            t = ((((1, 0), 1),),)
            if seed == M and y == (((0, t), 0), 1) and all(map(homogeneous, args)):
                return True


def forced(g):
    # Recognize the action on a fresh variable at input three.
    if not lam(g):
        return
    body = g[0]
    suffix = False
    while app(body):
        if app(body[0]) and homogeneous(body[0][0]) and homogeneous(body[1]):
            count, step = body[0]
            for a, b, name in ((1, 2, "loop"), (2, 1, "last")):
                op = (((((0, a), b),),),)
                target = (((M, op), M), M)
                if same((step, 1), (target, 1)) and (
                    name == "loop" or (count == body[1] == M and not suffix)
                ):
                    return name
        body = body[0]
        suffix = True
