"""Divergence under binders, on a head stack, or in a nonerasing product."""
from families import app, lam, drop, number, collision
from orbits import D, I, KNOT, ZERO, pure
from closure import TEST, at_least_two
from positive import free

OMEGA = D, D
H = (((1, 1),),)  # H x = K (x x)
DELAY = (((1, 0), (1,)),)  # F x = n x (K x)


def product(t):
    """Return 1 for a leaf, 2 for a product and 0 outside the grammar."""
    if lam(t):
        body = t[0]
        return int(app(body) and (pure(body) or body == ((0, 0), I)))
    if app(t):
        a, b = t
        if b == I:
            return 2 if product(a) == 2 else 0
        if product(a) and product(b):
            return 2
    return 0


def append_count(t):
    """x ↦ x B, possibly iterated by positive powers."""
    if lam(t) and app(t[0]) and t[0][0] == 0:
        b = t[0][1]
        if lam(b) and app(b[0]) and pure(b[0]):
            return True
    return app(t) and number(t[0]) and append_count(t[1])


def growing(t):
    if not app(t) or not app(t[0]):
        return False
    (count, step), seed = t
    if not at_least_two(count) or not number(seed):
        return False
    return append_count(step) or step in (((0, (0, D)),), (((0, 0), D),))


def tail(t):
    """A threshold and rule, subject to checking the finite prefix."""
    if not app(t):
        return
    a, b = t
    if t in (((0, 0), OMEGA), (D, ((0, 0), D)), (((0, 0), D), D)):
        return 0, "zero-identity"
    if t in ((D, DELAY), (((0, (1, 0)),), TEST), (DELAY, D)):
        return 2, "stack-return"
    if t == ((0, ((0, D),)), ZERO):
        return 3, "zero-seed"
    if t == (D, KNOT):
        return 0, "infinite-knot"
    if t == (KNOT, D):
        return 0, "rigid-loop"
    if t == (H, (0, D)):
        return 1, "hidden-collision"
    if t == (0, (OMEGA, 0)) or t == ((0, OMEGA), 0):
        return 1, "forced-omega"
    if a == 0 and b in (((OMEGA,),), (D, H), (H, D)):
        return 1, "constant-loop"
    if t in ((D, (0, H)), ((0, D), H), ((0, H), D)):
        return 1, "infinite-binders"
    if t == ((0, ((0, H),)), 0):
        return 2, "infinite-binders"
    if growing(t) or (a == 0 and growing(b)) or (b == 0 and growing(a)):
        return 2, "powered-collision"
    if b == 0 and app(a) and a[0] == D and collision(a[1]) == 1:
        return 1, "trailing-input"
    if b == 0 and collision(a) == 2:
        return 1, "trailing-input"


def cutoff(f):
    if product(f) == 2:
        return 0, "stack-product"
    if f == (D, ((0, ((0, I), 0)),)):
        return 0, "identity-return"
    if not lam(f):
        return
    t = f[0]
    if product(t) == 2 or (app(t) and product(t[0]) == 2):
        return 0, "stack-product"
    while lam(t) and 0 not in free(t[0]):
        t = drop(t[0])
    proof = tail(t)
    if proof:
        import atlas
        if all(isinstance(atlas.point(f, n), int) for n in range(proof[0])):
            return proof
