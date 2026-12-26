"""Synthesize a nonincreasing stack map and fold its iterates. Note 255."""
from arithmetic import I
from correlated42 import prefix
from negative42 import free as support
from reversal_table import Outside, require
from symbolic import app, free, lam, replace, small

# Relative bound d means a stack up to j+d. A map is a separate alternative.
MAP = 'map'


def class_of(t):
    if t==0:
        return {0}
    if t==1:
        return {MAP}
    if lam(t) and not free(t[0]):
        inside=class_of(replace(t[0],I))
        require(MAP not in inside)
        return {x+1 for x in inside}
    require(app(t))
    left,right=map(class_of,t)
    out=set()
    for x in left:
        for y in right:
            if x==MAP:
                require(y!=MAP)
                out.add(y)
            else:
                # A nonempty stack pops one. A numeral preserves a
                # stack bound, or iterates an endomap finitely often.
                out.add(max(x-1,0))
                out.add(y)
    return out


def preserves(g):
    return lam(g) and lam(g[0]) and class_of(g[0][0])=={0}


N = ('n','num',None)
Y = ('n','map',None)
POWER = ('n','transform',None)


def fold(t,g):
    """G is a closed map transformer. Retain the option of unfolding G G."""
    remaining=400
    def run(x):
        nonlocal remaining
        remaining-=1
        require(remaining>=0 and small(x,600))
        if not app(x):
            return x
        f=run(x[0])
        if f==g:
            arg=run(x[1])
            if arg in (N,Y):
                return Y
            return run(replace(g[0],arg))
        if lam(f):
            return run(replace(f[0],x[1]))
        arg=run(x[1])
        if f==N and lam(arg) and not free(arg[0]):
            return arg
        if f==N and arg in (g,POWER):
            return POWER
        if f==POWER and arg in (N,Y):
            return Y
        if f==N and arg==Y:
            return Y
        if f in (N,Y) and arg==N:
            return N
        raise Outside
    return run((t,N))==N


def iterate_g(g):
    """G m a = m^[q] (m (K a) a), q positive."""
    if lam(g) and lam(g[0]):
        b=g[0][0]
        if app(b) and b[0]==1:
            while app(b) and b[0]==1:
                b=b[1]
            return b==((1,(1,)),0)
    return False


def candidates(t):
    if type(t)==int:
        return
    if lam(t):
        if not support(t):
            yield t
    for s in t:
        yield from candidates(s)


def prove(t):
    if app(t) and t[0]==(((0,0),0),) and iterate_g(t[1]) and prefix(t):
        return 'yes','triple-map'
    for g in set(candidates(t)):
        try:
            if preserves(g) and fold(t,g) and prefix(t):
                return 'yes','stack-endomap'
        except (Outside,RecursionError):
            pass
