"""A comparison table for iterations of λa b.(b^[r] a) b. Note 229."""
from levels41 import factor
from negative42 import observe
from proof37 import homogeneous
from symbolic import I, app, free, lam, replace
from tier35 import simplify


def copies(step):
    # The outer binder a was stripped by factor.
    if lam(step) and app(step[0]) and step[0][1]==0:
        t=step[0][0]
        r=0
        while app(t) and t[0]==0:
            t=t[1]
            r+=1
        if r and t==1:
            return r


def depth(t):
    """Compile X_i. Depths here are multisets of positive count factors."""
    part=factor(t)
    if not part:
        return
    counts,step,seed=part
    r=copies(step)
    if not r or not lam(seed) or free(seed[0]):
        return
    a=replace(seed[0],I)
    if a==I or homogeneous(a):
        return r,a,tuple(counts)


def returns(t):
    if not app(t):
        return
    x,y=t
    left=depth(x)
    if not left:
        return
    r,a,clock=left
    if y==a or returns(y)==a:
        return a
    right=depth(y)
    if not right or right[:2]!=(r,a):
        return
    # Cancel common factors. Every remaining right factor is >=1.
    factors=list(right[2])
    for u in clock:
        if u not in factors:
            return
        factors.remove(u)
    return a


def staircase(t):
    """Unwind a decreasing stack with one or more copies at every height."""
    if not app(t) or t[1]!=I:
        return
    part=factor(t[0])
    if not part:
        return
    _,step,seed=part
    if not homogeneous(seed) or not lam(step):
        return
    u=step[0]
    if not app(u) or u[1]!=0:
        return
    while app(u) and u[1]==0:
        u=u[0]
    if u==(1,((0,1),)):
        return 'staircase-R'
    if u==(1,(1,)):
        return 'staircase-K'


def guarded(t):
    """Under λf, use only β-expansions consumed by a positive numeral."""
    eta=((1,0),)
    if not lam(t) or not app(t[0]) or t[0][1]!=eta or free(t[0][0]):
        return False
    part=factor(replace(t[0][0],I))
    if not part:
        return False
    _,step,seed=part
    if not homogeneous(seed) or not lam(step) or not app(step[0]):
        return False

    def tree(u):
        return u in (1,2) or (app(u) and all(map(tree,u)))

    return step[0][1]==eta and tree(step[0][0])


def prove(t):
    for f in dict.fromkeys((simplify(t),t)):
        if not lam(f):
            continue
        body=f[0]
        if guarded(body):
            rule='guarded-word'
        elif lam(body) and not free(body[0]):
            u=replace(body[0],I)
            rule=staircase(u)
            if not rule and returns(u)!=I:
                continue
            rule=rule or 'depth-zero'
        else:
            a=returns(body)
            if a is None or a==I:
                continue
            rule='depth-numeral'
        if type(observe(t,0,budget=4096)) is int:
            return 'yes',rule
