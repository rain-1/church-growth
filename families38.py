"""Structural rules for cases beyond finite evaluation."""
from arithmetic import M, I, K, KM, D, it, diagonal
from symbolic import app,lam
from proof37 import homogeneous
import depth36
import higher
import levels38


def peel(t):
    # Strip one unused binder on every update.
    if not (app(t) and app(t[0]) and t[0][0]==M):return False
    (_,step),seed=t
    if seed==it(K,M) or seed==it(((1,(1,)),),M):
        if lam(step) and app(step[0]) and step[0][0]==0:return True
        if step==((1,(0,I)),):return True
    if step==D and seed in (it(K,((1,0),)),it(diagonal((0,(2,))),M),
                            it(((((2,0),),),),M),(it(K,KM),M)):
        return True
    return False


def forced(f):
    # A x=x (λa.x^r (K a)), r>=2
    if app(f) and f[0]==D and lam(f[1]):
        e=f[1][0]
        if app(e) and e[0]==0 and lam(e[1]):
            b=e[1][0]
            k=0
            while app(b) and b[0]==1:
                k+=1
                b=b[1]
            if b==(1,) and k>=2:return 0
    if not lam(f):return
    t=f[0]
    a=diagonal((((0,1),0),1))
    b=diagonal((((1,0),0),1))
    # Any further operands may be present.
    while app(t):
        if t==(it(a,M),M):return 3
        if t==((it(b,M),M),M):return 3
        if t==it(it(a,M),M):return 3
        t=t[0]


def constructor(t):
    def valid(t):
        if homogeneous(t):return True
        if not app(t):return False
        x,y=t
        if app(x) and homogeneous(x[0]) and homogeneous(y):
            z=x[1]
            while app(z) and homogeneous(z[0]):z=z[1]
            if lam(z) and lam(z[0]) and depth36.constructor(z[0][0]):return True
        return valid(x) and valid(y)
    return app(t) and homogeneous(t[1]) and valid(t[0])


def double(t):
    # W2(X) preserves self-pair and numerical action.
    if homogeneous(t):return True
    if not app(t):return False
    x=t[0]
    while app(x) and homogeneous(x[0]):x=x[1]
    if stack(x) and double(t[1]):return True
    return (double(t[0]) or stack(t[0])) and double(t[1])


def stack(t):
    if not (app(t) and app(t[0]) and homogeneous(t[0][0]) and homogeneous(t[1])):
        return False
    s=t[0][1]
    while app(s) and homogeneous(s[0]):s=s[1]
    return s in (higher.DOUBLE,diagonal(((0,(0,1)),1)))


def maps(t):
    # Endomorphisms of the class containing I and all large numerals.
    if not (app(t) and app(t[0]) and homogeneous(t[0][0])):return
    (_,op),seed=t
    if seed!=I or not (lam(op) and lam(op[0])):return
    # With X an endomorphism, it may occur only as an operator here.
    def term(e):
        if e in (0,2,I,((1,0),)):return True
        return app(e) and (e[0]==1 or term(e[0])) and term(e[1])
    return term(op[0][0])


def decide(g):
    if (n:=forced(g)) is not None:return 'no','forced',n,''
    if not lam(g):return
    t=g[0]
    if q:=levels38.levels(g):return 'yes','levels',2,'%d %d'%q
    for r,test in [('peel',peel),('rank',constructor),('memory',double)]:
        if test(t):return 'yes',r,2,''
    if app(t) and homogeneous(t[1]) and maps(t[0]):
        # In this case also require preservation of positive numerals.
        body=t[0][0][1][0][0]
        def positive(e):
            if e in (0,2,((1,0),)):return True
            if not app(e):return False
            if e[0]==1:return positive(e[1])
            return positive(e[0]) or positive(e[1])
        if positive(body):return 'yes','maps',2,''
