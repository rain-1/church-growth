"""Summarize a changing map by its self-application, not its graph."""
from itertools import count

from indices import iteration, times, power, render
from scale import Unknown
from symbolic import app, I
from higher38cycle import lower


def extract(f):
    """Allow self-pair induction with ordinary numerical loops inside it."""
    serial = count()
    fuel = 2400

    def fresh():
        return 'v',next(serial)

    def number(x):
        if lower(x)<8: raise Unknown
        return 'N',x

    def run(t, env):
        if type(t)==int: return env[t]
        if t==I: return ('I',)
        if app(t): return act(run(t[0],env), run(t[1],env))
        return 'L',t[0],env

    def compose(k,h):
        if h[0]=='I': return h
        if h[0]=='N': return number(power(h[1],k))
        if h[0]=='P': return 'P',times(h[1],k),h[2]
        return 'P',k,h

    def numerical(v):
        if v[0]!='N': raise Unknown
        return v[1]

    def act(a,b, allow=False):
        nonlocal fuel
        fuel -= 1
        if fuel<0: raise Unknown
        if a[0]=='I': return b
        if a[0]=='old':
            if b!=a: raise Unknown
            return number(a[1])
        if a[0]=='L': return run(a[1],(b,)+a[2])
        if a[0]=='N': return compose(a[1],b)
        if a[0]!='P': raise Unknown
        _,k,g = a
        if b[0]=='N':
            x = fresh()
            try:
                output = numerical(act(g,number(x)))
                return number(iteration(k,b[1],x,output))
            except Unknown:
                pass
        if not allow: raise Unknown
        # The step is checked with a fresh map on which the only permitted
        # observation is a self-call. No numerical graph is assumed.
        v = fresh()
        y = act(g,('old',v,next(serial)))
        body = numerical(act(y,y))
        for i in range(3):
            try:
                start = numerical(act(b,b))
            except Unknown:
                b = act(g,b)
                continue
            if lower(k)<=i+1: raise Unknown
            d = iteration(('-',k,i+1),start,v,body)
            return act(g,('old',d,next(serial)))
        raise Unknown

    try:
        # Only permit the self-call rule at loops in the outer body.
        def visit(t):
            if app(t): return act(visit(t[0]),visit(t[1]),True)
            return run(t,(number('n'),))
        if len(f)==1:
            return render(numerical(visit(f[0])))
    except (Unknown, RecursionError):
        pass
