"""Compare two nested power loops from their first two outer steps (note 40)."""
from functools import cmp_to_key
import towers as t


def inner(e):
    lp,=set(t.loops(e[4]))
    return lp


def initial(e):
    _,c,s,v,g=e
    assert c==s=='n'
    return t.orbit(t.rewrite(g,v,'n'))


def clock(e):
    return t.compound(t.rewrite(inner(e)[1],e[3],'x'),t.STATE)


def band(e):
    n,x=t.N,t.STATE
    groups=[(x,), (t.mul(n,x),t.mul(x,x)), (t.power(x,n),),
            (t.power(n,x),t.power(x,x))]
    return next(j for j,g in enumerate(groups) if clock(e) in g)


def prefix(e,k=7):
    # The outer input now outruns every fixed-height expression in n.
    _,_,_,v,g=e
    lp=inner(e)
    _,_,s,w,b=lp
    def val(a,y=None):
        if a==v:
            return t.STATE
        if a=='n':
            return t.N
        if a==w:
            return y
        if type(a)==int:
            return t.const(a)
        if a==lp:
            return out
        return t.operate(a[0],val(a[1],y),val(a[2],y))
    out=val(s)
    for _ in range(k):
        out=val(b,out)
    return val(g),out,t.height(t.rewrite(t.rewrite(g,lp,'x'),v,'n'))


def normal(e):
    if type(e)!=tuple:
        return e
    op,*args=e
    if op=='*':
        args.sort(key=str)
    return (op,*map(normal,args))


def tied(a,b):
    """Return a proof that b wins at a common sufficiently large state."""
    def absorb(e):
        _,c,s,w,g=inner(e)
        if e[4]==t.rewrite(g,w,inner(e)):
            return (*e[:4],("iter",c,t.rewrite(g,w,s),w,g))
        return e
    if normal(absorb(a))==normal(absorb(b)):
        return 0,'identical'
    if clock(a)!=clock(b):
        assert t.compare(clock(a),clock(b))<0
        return -1,'second clock'
    _,x,h=prefix(a)
    _,y,j=prefix(b)
    D=t.power(t.STATE,t.const(10))
    if t.compare(t.tower(max(j-h,0),y),
                 t.power(t.tower(max(h-j,0),t.power(x,D)),D))>0:
        return -1,'second reserve'
    _,c,s,w,g=inner(b)
    if s==t.rewrite(g,w,b[3]) and inner(b)==b[4]:
        b=(*b[:4],t.rewrite(g,w,("iter",c,b[3],w,g)))
    if inner(a)==inner(b):
        # Same orbit, compare the outermost decorations.
        def end(e):
            return t.rewrite(e[4],inner(e),'y')
        for chain in [('y',('^','y','n'),('^','y','x0')),
                      ('y',('^','n','y'),('^','x0','y'))]:
            if end(a) in chain and end(b) in chain and chain.index(end(a))<chain.index(end(b)):
                return -1,'decoration'
    raise ValueError((a,b))


def validate(e):
    """Check the envelope hypotheses of note 40 before sorting."""
    _,count,start,v,body=e
    _,k,s,w,step=lp=inner(e)
    x,y,n='x0','x1','n'
    assert (count,start,v,w)==(n,n,x,y)
    assert k in [x]+[(op,a,b) for op in ('*','^') for a,b in ((x,x),(x,n),(n,x))]
    finish=t.rewrite(body,lp,'y')
    if band(e):
        assert s in (x,n) and finish=='y'
        assert step in [('^',base,y) for base in (x,y,n)]
        return
    assert s in [x,n]+[('^',a,b) for a in (n,x) for b in (n,x)]
    assert finish in ['y',('^',n,'y'),('^',x,'y'),('^','y',n),('^','y',x)]
    # At most two powers. Constants in the step are bounded by x squared.
    def valid(g):
        return g in (x,y,n) or (
            type(g)==tuple and g[0]=='^' and g[1] in (x,y,n) and
            (g[2] in (x,y,n) or
             (g[2][0] in ('^','*') and g[2][1] in (x,y,n) and
              g[2][2] in (x,y,n) and y in g[2])))
    assert valid(step) and t.height(t.rewrite(t.rewrite(step,x,n),y,'x'))>0


def chain(pool):
    # The syntax restrictions on this inventory are specified in note 40.
    for e in pool.values():
        validate(e)
    first={k:initial(e) for k,e in pool.items()}
    level={}
    pos=0
    for k,d,_ in t.chain(first):
        pos+=bool(d)
        level[k]=pos
    def cmp(a,b):
        return (band(pool[a])-band(pool[b]) or level[a]-level[b] or
                t.compare(clock(pool[a]),clock(pool[b])) or
                t.compare(prefix(pool[a])[0],prefix(pool[b])[0]))
    prev=None
    for k in sorted(pool,key=cmp_to_key(cmp)):
        if prev is None:
            yield k,-1,'first'
        elif band(pool[k])!=band(pool[prev]):
            yield k,-1,'clock band'
        elif level[k]!=level[prev]:
            sign,proof=t.relation(first[prev],first[k])
            assert sign==-1
            yield k,sign,('first',proof)
        else:
            yield k,*tied(pool[prev],pool[k])
        prev=k
