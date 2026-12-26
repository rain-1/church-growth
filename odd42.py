"""Odd powers of reversed application. See note 237."""
from arithmetic import M, KM, R
from correlated42 import prefix
from levels41 import factor
from proof37 import homogeneous
from symbolic import app, lam
from tier35 import simplify


class Outside(Exception):
    pass


def growth(op):
    # Under λa the input is 1. Both spellings preserve a trailing
    # argument whenever the reversed application produces an abstraction.
    while app(op) and homogeneous(op[0],1):
        op=op[1]
    if op==R[0] or op==((((1,2),0),),):
        return True
    # R (P a) under λa, P a positive odd power of a.
    if lam(op) and app(op[0]) and op[0][0]==0:
        u=op[0][1]
        while app(u) and homogeneous(u[0],2):
            u=u[1]
        return u==1
    return False


def height(t):
    """Lower bound at n=3. Zero means known numerical."""
    if homogeneous(t):return 0
    p=factor(t)
    if p and growth(p[1]):
        return height(p[2])+3**len(p[0])
    if not app(t):raise Outside
    x,y=t
    if x==y:
        height(x)
        return 0
    a,b=height(x),height(y)
    if not a:return b
    # An unknown positive height >=1 might become exactly zero after
    # an append. Reject this ambiguous intermediate case.
    if not b and a>=2:return a-1
    raise Outside


def restart(t):
    # L^j C_x is a numeral for j even, a reversal tower for j odd.
    suffix=app(t) and homogeneous(t[1]) and app(t[0]) and t[0][1]==KM
    if suffix:t=t[0][0]
    steps=0
    while (p:=factor(t)) and p[1]==((0,R),0):
        steps+=1
        t=p[2]
    if steps and homogeneous(t):
        if suffix or steps%2==0:
            return 'yes','paired-self-power'
        return 'no','unpaired-self-power',3


def prove(t):
    f=simplify(t)
    if lam(f):
        ans=restart(f[0])
        if ans and (ans[0]=='no' or prefix(t)):
            return ans
        try:
            if height(f[0])>0:
                return 'no','odd-height',3
        except Outside:
            pass
