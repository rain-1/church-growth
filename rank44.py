"""Close the right-rank calculus under application and extra probes."""

from arithmetic import Z
from proof37 import homogeneous
from symbolic import I, app, free, lam


def generator(body, zero):
    # A constructor always returns the right rank. No call may
    # combine two arguments both ending at the new variable.
    def visit(t):
        if type(t) == int:
            return t == 0, "Z" if t == 0 else "B"
        if t == I:
            return False, "I"
        if not app(t):
            raise ValueError
        l, a = visit(t[0])
        r, b = visit(t[1])
        if l and r:
            raise ValueError
        return r, "I" if a == "Z" else b

    try:
        ends, at_zero = visit(body)
        return ends and (not zero or at_zero == "Z")
    except ValueError:
        return False


def builds(t, zero):
    # A free leaf is assumed to belong to the carrier.
    if type(t) == int or t == I:
        return True
    if lam(t):
        return generator(t[0], zero)
    return app(t) and builds(t[0], zero) and builds(t[1], zero)


def tower(t, leaf, zero):
    if not (app(t) and app(t[0])):
        return False
    ns = 0
    op, seed = t
    while app(op) and homogeneous(op[0], leaf):
        ns += 1
        op = op[1]
    if not ns or not lam(op) or (leaf and free(op, 0)):
        return False
    if not builds(op[0], zero):
        return False
    if seed == I or homogeneous(seed, leaf):
        return True
    # A K M seed drops its first argument. Only the leading application
    # with a single operand is allowed in this case.
    return seed == (leaf + 1,) and app(op[0]) and op[0][0] == 0


def decide(f):
    if not lam(f):
        return
    t = f[0]
    if lam(t) and app(t[0]) and t[0][1] == I and tower(t[0][0], 1, False):
        return "rank-I"
    if app(t) and t[1] == Z and tower(t[0], 0, True):
        return "rank-Z"
    if app(t) and homogeneous(t[1]) and tower(t[0], 0, False):
        return "rank-N"


def certify(bits):
    import blc
    import tier35
    from resolve40 import probe

    g = tier35.simplify(blc.parse(bits))
    if (rule := decide(g)) and all(probe(g, i) == "+" for i in (0, 1)):
        return "yes", rule, "2"


if __name__ == "__main__":
    import continue40

    for size in (39, 40):
        continue40.update(size, certify, "round4.csv")
