"""Finite application calculus for finding non-numeral results (note 43)."""
from functools import lru_cache

from arithmetic import I, Z
from scale import Unknown
from symbolic import app,free


def abstract(f,n,cap=12,mod=12,*,recognize_one=False, trace=False):
    """Beta semantics over powers. Only use moduli whose powers stabilize by cap."""
    assert cap>=4 and mod in (2,6,12)
    # Optional refinement. k is the ordinary congruence representative.
    # Keep a short exact index expression alongside it until it overflows.
    def tag(k,expr=None):
        return (k,expr) if trace else k

    def value(x):
        return x[0] if trace else x

    def binary(op,x,y):
        a,b=value(x),value(y)
        z=pack(pow(a,b) if op=='^' else a*b)
        if not trace:return z
        u,v=x[1],y[1]
        if u is not None and v is not None and len(u)+len(v)<=48:
            return tag(z,'('+u+op+v+')')
        return tag(z)

    def pack(k):
        return k if k<cap else cap+(k-cap)%mod

    def number(k):
        return 'N',tag(pack(k),str(k))

    def compose(g,k):
        if g[0]=="const":
            return g
        if value(k)==1 or g==identity:
            return g
        if g[0]=='N':
            return 'N',binary('^',g[1],k)
        if g[0]=='power':
            return compose(g[1],binary('*',g[2],k))
        return 'power',g,k

    identity=('id',)
    neutral=('neutral',0)
    def run(t,env):
        if type(t)==int:
            return env[t]
        if app(t):
            return act(run(t[0],env),run(t[1],env))
        if t==I:
            return identity
        if recognize_one and t==(((1,0),),):
            return number(1)
        if t==Z:
            return number(0)
        if not free(t[0]):
            return 'const',run(t[0],(None,)+env)
        return 'lam',t[0],env

    budget=12000
    def act(g,x):
        # Tuple hashing follows every edge, even when the environment DAG
        # is tiny. Refuse an expanded key before the cache tries to hash it.
        todo=[g,x]
        for _ in range(4096):
            if not todo:
                return cached(g,x)
            t=todo.pop()
            if type(t)==tuple:
                todo.extend(t)
        raise Unknown

    @lru_cache(3000)
    def cached(g,x):
        nonlocal budget
        budget-=1
        if budget<0:
            raise Unknown
        if g[0]=='neutral':
            return ('neutral',min(2,g[1]+1))
        if g[0]=='const':
            return g[1]
        if g==identity:
            return x
        if g[0]=='N':
            if value(g[1])==0:
                return identity
            if value(g[1])==1:
                raise Unknown
            return compose(x,g[1])
        if g[0]=='lam':
            return run(g[1],(x,)+g[2])
        _,base,k=g
        k=value(k)
        seen={}
        for i in range(min(k,cap) + mod + 1):
            if i==k and k<cap:
                return x
            if x in seen:
                j=seen[x]
                period=i-j
                if j<=cap and mod%period==0:
                    vals=list(seen)
                    return vals[j+(k-j)%period]
                raise Unknown
            seen[x]=i
            x=act(base,x)
        raise Unknown

    try:
        g=act(run(f,()),('N',tag(pack(n),'n')))
        if g[0]=='N':
            return g
        h=act(g,neutral)
        if h[0]=='neutral':
            return 'short',g[0]
        body=act(h,neutral)
        if body[0]!='neutral':
            return 'long',body[0]
        if body[1]==2:
            return 'fork',2
    except (Unknown, RecursionError):
        pass
    finally:
        cached.cache_clear()
