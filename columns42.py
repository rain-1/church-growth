"""Three application laws for a constructor followed by a fixed or live operand."""
from arithmetic import M, I, KM
from correlated42 import prefix
from levels41 import factor
from proof37 import homogeneous
from symbolic import app, lam
from tier35 import simplify


def layers(t):
    """Decompose a nonempty stack of S a b = b a P, allowing mixed P."""
    depth=0
    while part:=factor(t):
        _,s,z=part
        if not (lam(s) and app(s[0]) and s[0][0]==(0,1) and homogeneous(s[0][1],2)):
            break
        t=z
        depth+=1
    return depth,t


def builder(t):
    while app(t) and homogeneous(t[0]):
        t=t[1]
    return lam(t) and lam(t[0]) and app(t[0][0]) and t[0][0][0]==(0,1) and homogeneous(t[0][0][1],2)


def numeric(t):
    return homogeneous(t) or (lam(t) and app(t[0]) and t[0][1]==0 and homogeneous(t[0][0],1))


def constant(t):
    if not app(t):return
    f,b=t
    k,a=layers(f)
    j,v=layers(b)
    if k and builder(a) and j and numeric(v):
        return 'consume-layer'
    if numeric(b) and app(f):
        u,w=f
        k,a=layers(u)
        j,v=layers(w)
        if k and builder(a) and (numeric(v) or not j and builder(w)):
            return 'one-more-operand'


def live(t):
    if not app(t):return
    f,b=t
    part=factor(f)
    if not part:return
    _,u,z=part
    # Under λa, L a = λb.b a b.
    nxt=(((0,1),0),)
    if z==I and u==(0,nxt) and numeric(b):
        return 'identity-layer'
    if z==KM and u==((0,0),nxt) and b in (M,I):
        return 'constant-layer'


def prove(t):
    f=simplify(t)
    if lam(f) and (why:=constant(f[0]) or live(f[0])) and prefix(t):
        return 'yes',why
