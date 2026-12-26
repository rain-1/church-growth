"""A syntactic obstruction to every Church output. See note 198."""
from blc import subst
from symbolic import app, lam, small, replace
from tier35 import reduce_pass


def safe(t):
    """No rigid atoms remain and no abstraction has a bare variable body."""
    if type(t) == int:
        return t >= 0
    return (not lam(t) or type(t[0]) != int) and all(map(safe, t))


def uses(t, d=0):
    if type(t) == int:
        return int(t == d)
    return sum(uses(a, d + lam(t)) for a in t)


def shrink(t):
    """Contract nonduplicating redexes from the inside out."""
    if type(t) == int:
        return t
    u = tuple(map(shrink, t))
    if app(u) and lam(u[0]) and uses(u[0][0]) < 2:
        return replace(u[0][0], u[1])
    return u


def prove(t, steps=48, budget=2048):
    """For closed t, follow t u v with two distinct fresh rigid atoms."""
    stack = [-2, -1]
    try:
        for _ in range(steps):
            while app(t):
                stack.append(t[1])
                t = t[0]
            if not (lam(t) and stack):
                break
            # At the head the substituend has no free de Bruijn indices.
            # Negative atoms stay rigid under blc.subst and symbolic.replace.
            t = subst(t[0], stack.pop())
            if not small(t, budget):
                break
            if not stack:
                for i in range(5):
                    if safe(t):
                        return "no", "erased-step-no-projection"
                    if i == 4 or not app(t):
                        break
                    u = tuple(map(reduce_pass, t))
                    if not small(u, budget * 4):
                        break
                    t = shrink(u)
                break
    except RecursionError:
        pass
    return None
