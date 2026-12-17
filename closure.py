"""Syntactic inductions for Church iterators. See notes 12–14."""
import families as fam
import positive
from families import app, lam, number
from orbits import I, D, K, ZERO

TEST = ((0, (1,)),)  # λx.x (K x)
REVERSE = (((0, 1),),)


def algebra(t, depth=0):
    """y and n are values. x is usable only as a map on values."""
    if t == depth or number(t, depth + 2) or t == I:
        return True
    if app(t):
        a, b = t
        return (a == depth + 1 or algebra(a, depth)) and algebra(b, depth)
    # An unused binder wraps a value in K.
    return lam(t) and algebra(t[0], depth + 1)


def variable_seed(step):
    if not lam(step):
        return
    body = step[0]
    if positive.free(body) <= {0} and positive.affine(body):
        return "affine-unroll"
    if lam(body):
        if algebra(body[0]):
            return "neutral-powers"
        if lam(body[0]):
            e = body[0][0]
            if app(e) and number(e[0], 3) and e[1] == (2, 0):
                return "constant-tower"
            if app(e) and e[0] == (2, 0) and (number(e[1], 3) or e[1] == (1,)):
                return "substitute"
    if (app(body) and app(body[0]) and number(body[0][0], 1)
            and body[0][1] == ((0, 1),) and number(body[1], 1)):
        return "append-power"


def value(t):
    """A positive numeral, identity, or either under constant binders."""
    if number(t) or t == I:
        return True
    if lam(t) and 0 not in positive.free(t[0]):
        return value(fam.drop(t[0]))
    if not app(t):
        return False
    it, seed = t
    if value(it) and value(seed):
        return True
    if not (app(it) and number(it[0])):
        return False
    step = it[1]
    if step in (K, TEST, ((0, I),)) and value(seed):
        return True
    if step == fam.ETA_SQUARE and seed == I:
        return True
    if step == ((0, 1),) and seed == ZERO:
        return True
    return False


def recognize(f):
    if not lam(f) or not app(f[0]):
        return
    u = f[0]
    a, b = u
    if value(u):
        return "constant-algebra"
    if number(a):
        rule = variable_seed(b)
        if rule:
            return rule
    if app(a) and number(a[0]) and number(b):
        step = a[1]
        if step == ((0, TEST),):
            return "test-fixed"
        if step == (((0, K), 0),):
            return "peel-pair"
        if lam(step) and lam(step[0]):
            e = step[0][0]
            if app(e) and e[0] == (1, 0) and (number(e[1], 2) or e[1] == I):
                return "append-thread"
    if app(a) and app(a[0]) and number(a[0][0]):
        (_, step), seed = a
        if step == REVERSE and value(seed) and b == I:
            return "reverse-identity"
        if step == REVERSE and seed == I and number(b):
            return "reverse-seed"
        if step == D and seed == K and number(b):
            return "double-K"
        if step == ((0, K),) and number(seed) and number(b):
            return "feed-K-final"


def prove(f):
    if positive.free(f):
        raise ValueError("closed program required")
    rule = recognize(f)
    if lam(f) and lam(f[0]) and app(f[0][0]):
        it, seed = f[0][0]
        if (app(it) and number(it[0], 1) and number(seed, 1)
                and it[1] == (((0, 0), 1),)):
            rule = "square-neutral"
    if rule:
        return dict(policy="closure", rule=rule, judgments=1)


def at_least_two(t):
    """For n >= 2, exponentiation of bases >= 2 stays >= 2."""
    if t == 0 or positive.literal(t):
        return t != (((1, 0),),)
    return app(t) and number(t[0]) and at_least_two(t[1])


def cutoff(f):
    if not lam(f):
        return
    u = f[0]
    if not positive.free(u) and fam.endless(u):
        return 0, "constant-" + fam.endless(u)
    if (app(u) and u[0] == D and app(u[1]) and u[1][1] == TEST
            and at_least_two(u[1][0])):
        import atlas
        if all(isinstance(atlas.point(f, i), int) for i in (0, 1)):
            return 2, "test-cycle"
    if not lam(u):
        return
    e = u[0]
    if app(e) and e[0] == D and e[1] == ((1, (0, 0)),):
        return 0, "rigid-knot"
    if app(e) and e[0] == ((1, (0, 0)),) and e[1] == D:
        return 0, "rigid-omega"
    if 0 not in positive.free(e):
        inner = fam.drop(e)
        import domains
        if domains.iterated_bottom((inner,)):
            return 1, "wrapped-bottom"
        if fam.positive_diverges((inner,)):
            import atlas
            if isinstance(atlas.point(f, 0), int):
                return 1, "wrapped-product"
