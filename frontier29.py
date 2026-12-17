"""Additional domain rules for the 29-bit census."""
from families import lam, drop
from persistent import N, certificate
from positive import free


def cutoff(f):
    import atlas
    p = special(f)
    if p and all(isinstance(atlas.point(f, n), int) for n in range(p[0])):
        return p
    rule = certificate(f)
    if rule:
        return 0, rule
    if not lam(f):
        return
    u = f[0]
    if lam(u) and 0 not in free(u[0]):
        import domains
        p = domains.cutoff((drop(u[0]),))
        if p:
            return p[0], "under-" + p[1]
    rule = certificate(u, (N,))
    if rule:
        zero = atlas.point(f, 0)
        if zero == "D":
            return 0, rule + "-zero"
        if isinstance(zero, int):
            return 1, rule + "-positive"


def special(f):
    from orbits import D
    from closure import TEST
    from families import app, number
    from persistent import trajectory
    if f == (((0, (0, 0)),), ((((0, 1), 0),),)):
        return 2, "diagonal-cycle"
    if f == ((((1, (0, 1)),),), TEST):
        return 2, "test-return"
    if not lam(f) or not app(f[0]):
        return
    a, b = f[0]
    if a == 0 and b == ((((0, (1, (2,))), 0),),):
        return 2, "test-loop"
    if a == D and lam(b):
        if b[0] in ((0, ((0, 1), 0)), (0, ((1, 0), 0)),
                    ((0, 1), (0, 0)), (((0, 1), 0), 0)):
            return 0, "numeral-return"
    if b == D and lam(a) and a[0] in (
            (0, ((0, 1), 0)), ((0, 1), (0, 0)), (((0, 1), 0), 0)):
        return 0, "numeral-duplicate"
    if app(a) and a[0] == 0 and lam(a[1]) and number(b) and trajectory(a[1][0]):
        return 2, "trajectory"
