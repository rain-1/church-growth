"""Finite orbits, neutral heads and forced subterms. See reports/09-orbits.md."""
import blc
import families as fam
import positive

I = (0,)
K = ((1,),)
D = ((0, 0),)
ZERO = ((0,),)
THREAD = ((((1, 0), 1),),)
KNOT = (((0, (1, 1)),),)


def reduct(f):
    # Only a closed root redex. blc.subst does not lift open arguments.
    if fam.app(f) and fam.lam(f[0]) and not positive.free(f):
        return blc.subst(f[0][0], f[1])


def orbit(t):
    if not fam.lam(t):
        return
    u = t[0]
    if not fam.app(u):
        return
    a, b = u
    if fam.number(a):
        if b == (((((2, 0), 2),),),):
            return "stabilize"
        if fam.lam(b) and fam.lam(b[0]):
            body = b[0][0]
            if (fam.app(body) and body[0] == 0 and fam.app(body[1])
                    and body[1][0] == 1 and fam.lam(body[1][1])
                    and fam.number(body[1][1][0], 3)):
                return "reset"
            if fam.app(body) and fam.number(body[0], 2) and body[1] == (1, (1,)):
                return "neutral-power"
    if fam.app(a) and fam.number(a[0]):
        step = a[1]
        if fam.number(b):
            if step == THREAD:
                return "thread"
            if step == ((((1, 1), 0),),):
                return "square"
            if step == ((0, ((0, I),)),):
                return "identity-list"
            if (fam.lam(step) and fam.app(step[0]) and step[0][0] == 0
                    and fam.lam(step[0][1]) and fam.app(step[0][1][0])
                    and step[0][1][0][0] == 0 and fam.number(step[0][1][0][1], 2)):
                return "constant-list"
        if step == ((0, K),) and fam.lam(b) and fam.number(b[0], 1):
            return "feed-K"
    if (fam.number(a) and flip(b)) or (flip(a) and fam.number(b)):
        return "flip"
    if (fam.number(b) and fam.app(a) and fam.number(a[1]) and fam.app(a[0])
            and fam.number(a[0][0]) and a[0][1] == ((0, ZERO),)):
        return "zero-orbit"


def flip(t):
    # C_r (lambda x.x (K n)) n
    return (fam.app(t) and fam.app(t[0]) and fam.number(t[0][0])
            and t[1] == 0 and t[0][1] == ((0, (2,)),))


def prove(f, limit):
    if positive.free(f):
        raise ValueError("closed program required")
    import domains
    for u in (domains.simplify(f), reduct(f), f):
        if u is None:
            continue
        if u != f:
            p = positive.search(u, limit, positive.POLICIES + positive.EXTRA + ("families",))
            if p:
                return dict(p, policy="orbits", rule="reduce-" + p["policy"])
        rule = orbit(u)
        if rule:
            return dict(policy="orbits", rule=rule, judgments=1)
        if u == (THREAD, THREAD):
            return dict(policy="orbits", rule="thread-diagonal", judgments=1)


def bottom(t):
    return not positive.free(t) and blc.run(t).status in ("loop", "pump")


def forced(t):
    """Under binders or a rigid head, a bottom argument is unavoidable."""
    if bottom(t):
        return True
    if fam.lam(t):
        return forced(t[0])
    args = []
    while fam.app(t):
        args.append(t[1])
        t = t[0]
    return type(t) == int and any(map(forced, args))


def pure(t):
    """An application tree with only the nearest binder as leaf."""
    return t == 0 or (fam.app(t) and pure(t[0]) and pure(t[1]))


def plain_product(t):
    if fam.lam(t):
        return fam.app(t[0]) and pure(t[0])
    return fam.app(t) and all(map(plain_product, t))


def cutoff(f):
    if fam.app(f) and plain_product(f):
        return 0, "closed-collision"
    if f == (KNOT, KNOT):
        return 1, "knot"
    if not fam.lam(f):
        return
    u = f[0]
    if not positive.free(u) and forced(u):
        return 0, "forced"
    if not fam.app(u):
        return
    a, b = u
    if a == 0:
        if fam.lam(b) and bottom(b[0]):
            return 1, "constant-bottom"
        if b in (((((0, 0), (1, 1)),),), ((((1, 1), (0, 0)),),)):
            return 2, "fork"
    if a == (0, D):
        depth = 0
        while fam.lam(b) and b != D:
            depth += 1
            b = b[0]
        if b == D:
            return depth + 1, "peel"
    if a == (0, ((0, D),)):
        depth = 0
        while fam.lam(b):
            depth += 1
            b = b[0]
        if b == depth:
            return depth + 2, "delayed-input"
    if a == ((0, (1,)),) and b == (0, D):
        return 2, "constant-self"
