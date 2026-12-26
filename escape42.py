"""A demanded chain of expanding powers, with exact domain. Note 250."""
from levels41 import factor
from proof37 import homogeneous
from symbolic import app, lam
from tier35 import simplify


def clock(t,leaf):
    """Recognize a nonempty composition of positive homogeneous clocks."""
    while app(t) and homogeneous(t[0],leaf):
        t = t[1]
    return t


def family(t):
    f = simplify(t)
    if not lam(f) or not (part:=factor(f[0])):
        return False
    _,u,z = part
    # F a = a (C_c a), A x = C_b (x T (K x)). Allow nested clocks.
    if not (app(u) and u[0]==0 and app(u[1]) and clock(u[1],1)==0 and lam(z)):
        return False
    if not (app(z[0]) and homogeneous(z[0][0],1)):
        return False
    core = clock(z[0],1)
    return bool(app(core) and core[1]==(1,) and app(core[0])
                and core[0][0]==0 and homogeneous(core[0][1],1))


def prove(t):
    if family(t):
        return 'no','demanded-power',3
