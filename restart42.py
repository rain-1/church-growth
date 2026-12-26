"""Numerical restarts, paired appends and long powers. Notes 260 and 261."""
from arithmetic import I
from correlated42 import prefix
from proof37 import homogeneous
from stack_round42 import split
from symbolic import app, lam
from tier35 import simplify
from levels41 import factor
from reversal_table import Outside, require
from tower_round42 import height


def copies(t):
    """Recognize F a b = b a ... a with a positive even multiplicity."""
    if not lam(t) or not lam(t[0]):
        return False
    b=t[0][0]
    k=0
    while app(b) and b[1]==1:
        k+=1
        b=b[0]
    return b==0 and k>=2 and k%2==0


def paired(u,tail):
    if not copies((u,)) or not tail:return
    if all(map(homogeneous,tail)):
        return 'even-word'
    if copies(tail[0]) and len(tail)>=2 and all(map(homogeneous,tail[1:])):
        return 'paired-builder'


def restart(cs,u,z):
    # The variable under the loop is a, the input is M.
    if not app(u) or not app(u[0]) or not app(u[0][0]):return
    (op,g),arg=u[0]
    last=u[1]
    if op==0:
        if g==((1,((0,1),)),):
            if arg==0 and last==I and cs==[z]:
                return 'yes','identity-descent'
            if homogeneous(arg,1) and homogeneous(last,1):
                return 'no','early-restart',3
        if (lam(g) and app(g[0]) and homogeneous(g[0][0],2)
                and g[0][1]==((0,1),) and arg==0 and homogeneous(last,1)):
            return 'no','powered-restart',3
        if (g==((((2,0),1),),) and arg==0 and homogeneous(last,1)
                and cs==[z]):
            return 'yes','argument-powers'
    if (homogeneous(op,1) and g==(((0,(2,1)),),) and arg==last==0
            and cs==[z] and z==lower(op)):
        return 'yes','payload-powers'


def lower(t):
    return 0 if t==1 else tuple(map(lower,t))


def cycle(t,n):
    """Track arbitrary applications of a loop with a three-state odd orbit."""
    if homogeneous(t):return 0
    part=factor(t)
    if part and homogeneous(part[2]):
        clocks,u,_=part
        if (app(u) and u[1]==((0,1),) and app(u[0]) and u[0][0]==0
                and homogeneous(u[0][1],1)):
            if n%2==0:return 1
            k=1
            for x in clocks:k=k*height(x,n)%3
            return k
    require(app(t))
    a,b=(cycle(x,n) for x in t)
    if not a:return b
    if not b:return a-1
    require(n%2)
    return 0


def prove(t):
    f=simplify(t)
    if not lam(f):return
    for cs,u,z,tail in split(f[0]):
        if not homogeneous(z):continue
        if tail:
            rule=paired(u,tail)
            if rule and prefix(t):return 'yes',rule
        else:
            ans=restart(cs,u,z)
            if ans and (ans[0]=='no' or prefix(t)):return ans
    try:
        if all(cycle(f[0],n)==0 for n in (2,3,5,7)) and prefix(t):
            return 'yes','three-state'
    except Outside:
        pass
