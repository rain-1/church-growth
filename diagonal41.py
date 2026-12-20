"""Lift fixed divergent subexpressions to whole intervals. See notes 123 and 124."""

import dag38
import guard41
import round6
from levels41 import factor
from proof37 import homogeneous
from symbolic import I, app, free, lam, replace, small


def prefix(t, head):
    while t != head:
        if not app(t):
            return False
        t = t[0]
    return True


def families(f):
    """Yield seed, update, height offset and the term to test over X and M."""
    if not lam(f):
        return
    args = []
    t = f[0]
    while app(t):
        if tower := factor(t):
            _, step, seed = tower
            if prefix(step, 0):
                yield seed, step, 0, 0
            if args and lam(step):
                b = step[0]
                u = b
                while app(u):
                    if u[0] == 1 and not free(u):
                        yield seed, step, 1, replace(u, I)
                    u = u[0]
                if (
                    app(b)
                    and b[0] == 0
                    and lam(b[1])
                    and prefix(b[1][0], ((0, 2), 1))
                    and len(args) >= 2
                    and all(homogeneous(x) for x in args[:2])
                ):
                    yield seed, step, 2, (0, 0)
        args.insert(0, t[1])
        t = t[0]


def direct(f, n, mod, cap=4):
    for delay in (0, 1, 2):
        r = guard41.check(f, n, cap, mod, delay)
        if r and r[0] == 0:
            return delay


def tail(f, parity=None):
    for seed, step, offset, target in families(f):
        v = seed
        for height in range(1, 6):
            v = replace(step, v)
            if not small(v, 400):
                break
            goal = (replace(target, v),)
            for mod in (2, 6, 12):
                branches = []
                for n in range(4, 4 + mod):
                    if parity is not None and n % 2 != parity:
                        continue
                    delay = direct(goal, n, mod)
                    if delay is None:
                        break
                    branches.append(delay)
                else:
                    return height, offset, mod, tuple(branches)


def classify(f):
    """Finite initial string and the verdict at even and odd inputs thereafter."""
    if result := tail(f):
        suffix = "--"
    else:
        for parity in (0, 1):
            if dag38.classify(f, 5 - parity, 4, 2, 10000, 4) == "+" and (result := tail(f, parity)):
                suffix = ("-+", "+-")[parity]
                break
        else:
            return
    h, d, _, _ = result
    initial = ""
    for n in range(max(4, h + d)):
        if round6.point(f, n):
            initial += "+"
        elif direct(f, n, 12, 8) is not None:
            initial += "-"
        else:
            return
    return initial, suffix, result


def complete(f):
    """First try propagation up the tower, then a direct even/odd split."""
    if v := classify(f):
        return v
    signs = []
    for n in range(4, 6):
        if direct(f, n, 2) is not None:
            signs.append("-")
        elif dag38.classify(f, n, 4, 2, 10000, 4) == "+":
            signs.append("+")
        else:
            return
    initial = ""
    for n in range(4):
        if round6.point(f, n):
            initial += "+"
        elif direct(f, n, 12, 8) is not None:
            initial += "-"
        else:
            return
    return initial, "".join(signs), (0, 0, 2, ())


def domains():
    import blc
    import round13

    yield ["reduct", "prefix", "even", "odd", "height", "offset", "modulus", "delays"]
    for row in round13.rows():
        if row["proof"] != "guard":
            continue
        b = row["reduct"]
        if answer := complete(blc.parse(b)):
            initial, suffix, (h, d, m, delays) = answer
            n = int(row["input"])
            assert (initial[n] if n < len(initial) else suffix[n % 2]) == "-"
            yield [b, initial, *suffix, h, d, m, " ".join(map(str, delays))]


if __name__ == "__main__":
    from pathlib import Path

    from continue40 import write

    write(Path("results"), "domains13.csv", domains())
