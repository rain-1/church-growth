"""A constant in an operand can consume a whole level. Note 257."""
from arithmetic import M
from correlated42 import prefix
from proof37 import homogeneous
from stack_round42 import split
from symbolic import lam
from tier35 import simplify

G = ((0,(1,)),)        # G b = b (K b)
F = ((((0,(1,)),1),),) # F a b = b (K b) a


def prove(t):
    f=simplify(t)
    if not lam(f):
        return
    for cs,u,z,tail in split(f[0]):
        if not homogeneous(z) or not tail or not all(map(homogeneous,tail)):
            continue
        if u==(0,F) and prefix(t):
            return 'yes','fixed-diagonal'
        if u==(((0,G),1),) and len(tail)>=2:
            if (cs==[M] or cs==[tail[0]]) and prefix(t):
                return 'yes','constant-descent'
