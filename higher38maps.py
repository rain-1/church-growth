"""Lift an index calculation to a recursive map on numerical inputs."""
from dataclasses import dataclass

from symbolic import app,lam
from scale import Unknown


@dataclass(frozen=True)
class Map:
    count: object


def step(t,env):
    if isinstance(t,int):
        return env[t]
    if not app(t):
        raise Unknown
    a,b = (step(w,env) for w in t)
    if isinstance(a,Map):
        if isinstance(b,Map):
            raise Unknown
        return 'h',a.count,b
    if isinstance(b,Map):
        return Map(a if b.count==1 else ('*',a,b.count))
    return '^',b,a


def index(t,env):
    a=step(t,env)
    if isinstance(a,Map):
        raise Unknown
    return a


def render(a):
    if not isinstance(a,tuple):
        return str(a)
    kind,left,right=a
    x,y=render(left),render(right)
    if kind=='h':
        return 'h'+('' if left==1 else '^['+x+']')+'('+y+')'
    return '('+x+kind+y+')'


def depends(t):
    if isinstance(t,tuple):
        return t[0]=='h' or depends(t[1]) or depends(t[2])
    return t=='x'


def fixed(t):
    """All calls to h have a repetition count independent of x and h."""
    if not isinstance(t,tuple):return True
    if t[0]=='h' and depends(t[1]):return False
    return fixed(t[1]) and fixed(t[2])


def has_map(t):
    return isinstance(t,tuple) and (t[0]=='h' or has_map(t[1]) or has_map(t[2]))


def growth(t):
    """0 small, 1 at least n, 2 at least x, 3 square, 4 half diagonal."""
    if not isinstance(t,tuple):
        return {1:0,'n':1,'x':2}[t]
    op,l,r=t
    a,b=growth(l),growth(r)
    if op=='h':
        if a>=2 and b>=1:
            return 4
        if b>=2:
            return max(3,b)
        return b
    if op=='^' and a>=1 and b>=1 and max(a,b)>=2:
        return max(3,a,b)
    return max(a,b)


def first(t,start):
    """Eliminate calls to the identity or constant-n map."""
    if not isinstance(t,tuple):return t
    op,l,r=t
    if op=='h':return 'n' if start=='n' else first(r,start)
    return op,first(l,start),first(r,start)


def seed(t):
    if lam(t):
        return index(t[0],('x','n'))
    return '^','x',index(t,('n',))


def equation(t):
    if not (app(t) and app(t[0])): raise Unknown
    (k,op),base=t
    depth=index(k,('n',))
    while app(op):
        depth='*',depth,index(op[0],('n',))
        op=op[1]
    if not lam(op):raise Unknown
    a=op[0]
    if lam(a):
        body,copies=a[0],1
    elif app(a) and lam(a[1]):
        body,copies=a[1][0],index(a[0],(Map(1),'n'))
    else:
        raise Unknown
    if depends(copies):
        raise Unknown
    update=index(body,('x',Map(1),'n'))
    return seed(base),depth,update,copies


def walk(t):
    if app(t):
        yield t
        yield from walk(t[0])
        yield from walk(t[1])


def consumer(t,loop):
    if t==loop:return Map(1)
    if t==0:return 'n'
    if not app(t):raise Unknown
    return step((0,1),tuple(consumer(child,loop) for child in t))


def compile_map(f):
    """Compile the body of a lambda containing a repeated map constructor."""
    if not lam(f):return
    for loop in walk(f[0]):
        try:
            start,k,body,copies=equation(loop)
            out=consumer(f[0],loop)
            if isinstance(out,Map) or not has_map(out):continue
        except Unknown:
            continue
        if fixed(body):
            result='primitive recursive'
        elif growth(body)>=4 and (growth(start)>=3 or
                  start in ('x','n') and growth(first(body,start))>=3):
            result='dominates all primitive recursive functions'
        else:
            result='map recurrence'
        return tuple(map(render,(start,k,body,copies,out)))+(result,)
