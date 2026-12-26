"""Operators that spend height on entry, including self-application. Note 253."""
from functools import lru_cache

from arithmetic import I,K,KZ,M,R
from correlated42 import prefix
from proof37 import homogeneous
from reversal_table import Reversals, Outside, moving, slide, pack, require
from stack_round42 import split
from supply42 import power, count, decompose, right
from symbolic import app, lam
from tier35 import simplify


def stair(u):
    # H a b = a (Q_r b) b W, Q_r b c = c^[r] b.
    if lam(u):
        h,args=decompose(u[0])
        if (h==1 and len(args)>=2 and lam(args[0]) and right(args[0][0],1)
                and args[1]==0 and all(x==0 or homogeneous(x,2) for x in args[2:])):
            return True


def stair_seed(z):
    if z==I or homogeneous(z):
        return True
    clocks,head=power(z)
    return bool(clocks and lam(head) and stair(head[0]))


def spend(counts,u,z,tail):
    if not tail or not all(map(homogeneous,tail)):
        return
    if stair(u) and stair_seed(z):
        return 'nested-staircase'
    if (app(u) and u[0]==0 and homogeneous(u[1],1)
            and lam(z) and app(z[0]) and z[0][0]==0 and z[0][1]==R
            and len(tail)>=2):
        # The first append supplies the tower height, the second its seed.
        if u[1]==1 or replace_clock(u[1]) in counts:
            return 'builder-entry'
    if app(u) and u[1]==0 and app(u[0]) and u[0][0]==0 and homogeneous(u[0][1],1):
        cs,op=power(z)
        if cs and op==K and (cs==[M] or count(cs)<=count(counts)):
            return 'self-pop'
    # Beta expansion at the live operand.
    if z==I and u==(0,(((0,1),((1,0),)),)):
        return 'live-operand'


def replace_clock(t):
    return M if t==1 else tuple(map(replace_clock,t))


def supplied(counts,u,z,tail):
    if u==R[0] and z==KZ and len(tail)==1:
        cs,g=power(tail[0])
        if (count(cs)==count(counts) and lam(g) and app(g[0])
                and g[0][0]==0 and homogeneous(g[0][1],1)):
            return 'zero-cycle'
    if not tail or not homogeneous(z) or not all(map(homogeneous,tail[1:])):
        return
    if (lam(u) and app(u[0]) and u[0][1]==1 and app(u[0][0]) and u[0][0][1]==0
            and homogeneous(u[0][0][0],2)):
        f=tail[0]
        if (lam(f) and app(f[0]) and f[0][0]==0 and homogeneous(f[0][1],1)
                and counts==[M]):
            return 'iterator-entry'


@lru_cache(None)
def interruption():
    """The first two copies on K return the child. Audit the rest."""
    rows=0
    for n in range(2,36):
        c=Reversals(pack(n))
        try:
            h=n-1 if n<24 else moving(n-1)
            j=h-1 if type(h)==int else slide(h,-1)
            if n==2:
                p=c.X(0)
            elif n%12==8:
                # Note 204. n-3 odd actions from a strong numeral.
                require(n%3==2)
                p=(j,16)
            else:
                p=c.predict((h,pack(n-2)),c.X(j))
            m=c.X(0)
            require(c.predict(c.predict(p,m),m)[0]==0)
            rows+=c.verify()
        finally:
            c.clear()
    return rows


def prove(t):
    f=simplify(t)
    if not lam(f):
        return
    for cs,u,z,tail in split(f[0]):
        why=spend(cs,u,z,tail) or supplied(cs,u,z,tail)
        if cs==[M] and u==R[0] and z==M and tail[:4]==(M,K,M,M) and all(map(homogeneous,tail[4:])):
            try:
                interruption()
                why='two-copies'
            except Outside:
                pass
        if why and prefix(t):
            return 'yes',why
