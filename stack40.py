"""Induction on stacks of constant and reversal functions. See note 85."""
from functools import cache
from symbolic import I,K,app,free
from arithmetic import R
from scale import Unknown

# Count a*n^n + b*n^2 + c*n + d on n>=8. None is an arbitrary count >=2.
ZERO=(0,0,0,0)
ONE=(0,0,0,1)
N=(0,0,1,0)
P=(1,0,0,0)


def add(x,y,d=1):
    if x is None or y is None:raise Unknown
    return tuple(a+d*b for a,b in zip(x,y))


def lower(x):
    if x is None:return 2
    a,b,c,d=x
    if a<0:raise Unknown
    # n^n >= 8^6 n^2 on this tail. Expand the lower polynomial at 8.
    b+=a*8**6
    if b<0 or 16*b+c<0:raise Unknown
    return 64*b+8*c+d


def mul(x,y):
    if x==ONE:return y
    if y==ONE:return x
    if None in (x,y):return None
    a,b,c,d=x
    u,v,w,z=y
    if (a or b) and (u or v or w) or (u or v) and c:return None
    return a*z+u*d,b*z+v*d+c*w,c*z+w*d,d*z


def residue(x,n,m):
    if m==1:return 0
    if x is None or m not in (2,3,4,6,12):raise Unknown
    a,b,c,d=x
    return (a*pow(n,n,m)+b*n*n+c*n+d)%m


def tail(f,n,exact=False):
    fuel=8000
    ident=('id',)
    word=('word',)
    fun=('f',)
    num=('N',(0,0,0,n) if exact else N)
    serial=0

    def push(t,p,x):
        if p==ZERO:return x
        if x[0]==t:p,x=add(p,x[1]),x[2]
        if lower(p)<1:raise Unknown
        return t,p,x

    def evaluate(t,env):
        if type(t)==int:return env[t]
        if app(t):
            g=evaluate(t[0],env)
            if g[0]=='K':return act(g,None)
            return act(g,evaluate(t[1],env))
        if t==I:return ident
        if t==(((1,(1,0)),),) or t==(((1,(1,(1,0))),),):return 'N',None
        if t==K:return ('build','K')
        if t==R:return ('build','R')
        b=t[0]
        if not free(b):return push('K',ONE,evaluate(b,(None,)+env))
        if app(b) and b[0]==0 and not free(b[1]):
            return push('R',ONE,evaluate(b[1],(None,)+env))
        if app(b) and b[1]==0 and not free(b[0]):
            h=evaluate(b[0],(None,)+env)
            if h[0] not in ('word','f','marker'):return h
        return 'lam',b,tuple(v if v is not None and free(t,i) else None for i,v in enumerate(env))

    def power(x,k):
        if x==ident or x[0]=='K':return x
        if x[0]=='N':
            if exact and x[1]==k==num[1]:return 'N',(0,0,0,n**n)
            return 'N',P if x[1]==k==N else None
        if x[0]=='pow':return 'pow',mul(x[1],k),x[2]
        return 'pow',k,x

    def step(g,x):
        nonlocal fuel
        fuel-=1
        if fuel<0:raise Unknown
        a=g[0]
        if a=='N':return power(x,g[1])
        if a=='K':return push(a,add(g[1],ONE,-1),g[2])
        if a=='R':
            if x[0]=='R':
                if g[1]==x[1]:return act(g[2],x[2])
                p=add(g[1],x[1],-1)
                try:
                    if lower(p)>0:return act(push('R',p,g[2]),x[2])
                except Unknown:pass
                return act(g[2],push('R',add(x[1],g[1],-1),x[2]))
            return act(x,push('R',add(g[1],ONE,-1),g[2]))
        if a=='build':return push(g[1],ONE,x)
        if a=='pow':return repeat(g[1],g[2],x)
        if a=='lam':return evaluate(g[1],(x,)+g[2])
        if g==ident:return x
        if g==fun and x==word:return word
        raise Unknown

    def act(g,x):
        # Avoid hashing large unfolded environments.
        todo=[g,x]
        for _ in range(1000):
            if not todo:return cached(g,x)
            v=todo.pop()
            if type(v)==tuple:todo.extend(v)
        raise Unknown

    cached=cache(step)

    def after(op,x,q,d):
        # q/d steps remain. q is nonnegative and divisible by d.
        seen={}
        for i in range(14):
            if q==(0,0,0,d*i):return x
            if x in seen:
                j=seen[x]
                if lower(q)<j*d:raise Unknown
                period=i-j
                a=0 if period==1 else residue(q,n,period*d)//d
                return list(seen)[j+(a-j)%period]
            seen[x]=i
            x=act(op,x)
        raise Unknown

    def jump(op,x,k):
        nonlocal serial
        if x[0] not in ('K','R') or k is None:raise Unknown
        typ,q,base=x
        for depth in range(1,min(4,lower(q))+1):
            serial+=1
            m=('marker',serial)
            try:
                y=act(op,push(typ,(0,0,0,depth),m))
                if y==m:p=ZERO
                elif y[0]==typ and y[2]==m:p=y[1]
                else:continue
                if any(p[:3]):continue
                delta=p[-1]-depth
                end=add(q,k,delta)
                try:
                    if delta>=0 or lower(add(end,ONE,-delta))>=depth:
                        return push(typ,end,base)
                except Unknown:pass
                if delta<0 and depth>=-delta:
                    r=depth-1-(depth-1-residue(q,n,-delta))%(-delta)
                    remain=add(add(ZERO,end,-1),ONE,r)
                    if lower(remain)>=0:return after(op,push(typ,(0,0,0,r),base),remain,-delta)
            except Unknown:pass
        raise Unknown

    def repeat(k,op,x):
        if op[0]=='build' and k is not None:return push(op[1],k,x)
        visited={}
        for i in range(16):
            if k==(0,0,0,i):return x
            if x in visited:
                j=visited[x]
                if lower(k)<j:raise Unknown
                return list(visited)[j+(residue(k,n,i-j)-j)%(i-j)]
            if i<=3 and lower(k)>i and k is not None:
                try:return jump(op,x,add(k,ONE,-i))
                except Unknown:pass
            visited[x]=i
            x=act(op,x)
        raise Unknown

    try:
        x=act(evaluate(f,()),num)
        if x[0]=='N':return True
        if x[0] in ('word','f','marker'):return False
        y=act(x,fun)
        if y[0] in ('word','f','marker'):return False
        return act(y,word)==word
    except (Unknown,RecursionError):
        return False
    finally:cached.cache_clear()


def prove(f):
    return all(tail(f,n) for n in range(8,20))
