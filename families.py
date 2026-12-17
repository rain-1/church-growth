"""Symbolic families for positive Church inputs. See notes 6 and 7."""
import positive as pos


def app(t):
    return type(t) == tuple and len(t) == 2


def lam(t):
    return type(t) == tuple and len(t) == 1


def drop(t, depth=0):
    """Remove a binder known to be unused."""
    if type(t) == int:
        if t == depth:
            raise ValueError("used binder")
        return t - (t > depth)
    return tuple(drop(x, depth + lam(t)) for x in t)


def erase(t):
    """Contract erasing redexes, even under lambdas."""
    if not app(t):
        return (erase(t[0]),) if lam(t) else t
    f, x = map(erase, t)
    if lam(f) and 0 not in pos.free(f[0]):
        return drop(f[0])
    return f, x


def number(t, index=0):
    if t == index or pos.literal(t):
        return True
    return app(t) and all(number(x, index) for x in t)


def tower(t):
    # Arbitrarily wrapped positive numerals form an application algebra.
    if number(t):
        return True
    if not app(t):
        return False
    f, x = t
    if tower(f) and tower(x):
        return True
    if not (app(f) and number(f[0]) and tower(x)):
        return False
    return f[1] in (((1,),), ((0, (1,)),))


REVERSE = (((0, 1),),)
PUSH = ((0, ((0, 1),)),)
ETA_SQUARE = ((0, ((1, 0),)),)
WRAP_TEST = (((0, (1, (2,))),),)


def numerical_list(t):
    if number(t):
        return True
    if not app(t):
        return False
    f, seed = t
    if numerical_list(f) and number(seed):
        return True
    return app(f) and number(f[0]) and f[1] == PUSH and numerical_list(seed)


def recognize(t):
    if not lam(t):
        return
    u = t[0]
    if tower(u):
        return "tower"
    if numerical_list(u):
        return "lists"
    if not app(u):
        return
    f, seed = u
    if number(f) and seed == WRAP_TEST:
        return "wrapped-test"
    if app(f) and number(f[0]) and f[1] == ETA_SQUARE and number(seed):
        return "eta-square"
    if (app(f) and app(f[0]) and number(f[0][0]) and f[0][1] == REVERSE
            and number(f[1]) and number(seed)):
        return "reverse"


def prove(t, limit):
    if pos.free(t):
        raise ValueError("closed term required")
    u = erase(t)
    if u != t:
        p = pos.search(u, limit, pos.POLICIES + pos.EXTRA)
        if p:
            return dict(p, rule="erase-" + p["policy"], policy="families")
    rule = recognize(u)
    if rule:
        return dict(rule=rule, policy="families", judgments=1)


def product(t, index, leaf):
    """Locate a product in the grammar of unary powers and applications."""
    if t == leaf:
        return 1
    if not app(t):
        return 0
    if number(t[0], index):
        return product(t[1], index, leaf)
    return 2 if all(product(v, index, leaf) for v in t) else 0


def duplicator(t):
    return lam(t) and product(t[0], 1, 0) == 2


def collision(t):
    if duplicator(t):
        return 1
    if not app(t):
        return 0
    if number(t[0]):
        return collision(t[1])
    return 2 if all(collision(v) for v in t) else 0


def positive_diverges(t):
    if not lam(t):
        return False
    u = t[0]
    # Also expose a self-application encoded by an outer duplicator.
    if app(u) and u[0] == ((0, 0),):
        u = u[1], u[1]
    return collision(u) == 2


def endless(t):
    t = erase(t)
    if t == (((0, 0),), ETA_SQUARE):
        return "eta-loop"
    if t == (((0, 0),), ((0, (0, (1,))),)):
        return "return"
