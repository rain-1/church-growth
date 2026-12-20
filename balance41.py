"""Inductive cancellation with arbitrary discarded arguments. Notes 132-133."""

from arithmetic import APP_I, KM, D, I, K, M, Z
from levels41 import factor
from proof37 import homogeneous
from symbolic import app, lam, replace, small
from tier35 import reduce_pass


def same(a, b):
    # Both terms can be open. No eta equivalence.
    for _ in range(12):
        if a == b:
            return True
        if not (small(a, 100) and small(b, 100)):
            break
        a, b = reduce_pass(a), reduce_pass(b)
    return False


def wrap(x):
    return (replace(x, None, 0, 1),)


def split(t):
    args = []
    while app(t):
        if tower := factor(t):
            yield tower, args
        args = [t[1], *args]
        t = t[0]


def direct(t):
    for (counts, y, seed), args in split(t):
        # y = G X, open in X=0 and the external numeral M=1.
        x, m, v = 0, 1, 2
        if not args:
            if (inner := factor(seed)) and sorted(inner[0], key=repr) == sorted(
                counts, key=repr
            ):
                _, add, base = inner
                if add == (1,) and (homogeneous(base) or base == Z):
                    if same(replace(y, wrap(v)), v):
                        return "peel"
                    # G(K v) = λb.v b with v an abstraction.
                    if same(replace(y, wrap(v)), ((v + 1, 0),)):
                        return "peel"
            if counts == [M] and seed == M:
                if y == ((1, ((1, APP_I), wrap(0))),):
                    return "slide"
                if y == (((((1, K), 1), 0), I),):
                    return "boundary"
                if y == (((1, (((1, (1,)),),)), 0), I):
                    return "build"
        if len(args) != 1:
            continue
        a = args[0]
        if counts == [M] and a == M:
            if (
                (homogeneous(seed) or seed in (I, KM))
                and same((y, Z), x)
                and same((y, m), ((m, ((0, Z),)), x))
            ):
                return "undo"
            if (seed == I or homogeneous(seed)) and (
                same((y, wrap(v)), v)
                and same((y, I), wrap((x, I)))
                and same((y, m), (m, wrap(((m, x), I))))
            ):
                return "drop"
        if a == D and counts and y == ((0, (0, (2,))),) and seed in (KM, (Z,)):
            return "diagonal"


def repeated(t):
    # Apply the final tower itself to an argument as many times as it was built.
    if not app(t) or not app(t[0]) or not homogeneous(t[0][0]):
        return
    clock, tower = t[0]
    if not (parts := factor(tower)):
        return
    counts, y, seed = parts
    if counts != [clock]:
        return
    a = t[1]
    x, m, v = 0, 1, 2
    if a == Z and same((y, wrap(v)), wrap(v)):
        return "fixed"
    if a != clock:
        return
    # Compare open terms with the actual symbolic clock shifted over X.
    m = replace(clock, None, 0, 1)
    if same((y, wrap(v)), v) and seed == Z and same((y, m), (m, wrap((x, m)))):
        return "grow"
    if (seed in (I, Z) or homogeneous(seed)) and (
        same((y, I), wrap((x, I)))
        and same((y, m), wrap(((m, x), I)))
        and same((y, wrap(v)), wrap((v, I)))
    ):
        return "echo"
    if seed == KM and same(y, ((0, (1, K)),)):
        return "send"


def decide(f):
    if lam(f):
        return direct(f[0]) or repeated(f[0])
