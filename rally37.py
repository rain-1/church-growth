"""Compare a variable inner clock after substituting the first answer (note 68)."""
from dataclasses import dataclass,replace
from functools import cmp_to_key
import feedback36
import finish34
import phase36
import place36
import races
import towers as t

N,X,Y='n','x0','x1'
P=('^',N,N)
ERR=(ValueError,AssertionError,KeyError,TypeError,IndexError,AttributeError,SyntaxError)


@dataclass(frozen=True)
class Round:
    count:int
    expr:tuple
    first:t.Orbit
    second:t.Orbit
    finish:object
    slope:int
    offset:int


def compile(e):
    h,=set(t.loops(e))
    _,count,z,x,g=h
    assert x==X and z in (N,P,('^',N,P))
    end=t.rewrite(e,h,'x')
    assert end in ('x',('^',N,'x'),('^',N,('^',N,'x')),('^','x',P),('^',N,('^','x','n')))
    _,k,s,y,b=v=races.inner(h)
    assert y==Y and X in str(k) and Y in str(b)
    offset=0
    if type(k)==tuple and k[0]=='-':
        k,offset=k[1:]
        assert offset in (1,2,3)
    assert not any(t.loops(k)) and not any(t.loops(s)) and not any(t.loops(b))
    step=t.rewrite(t.rewrite(b,x,N),y,'x')
    slope=t.height(step)
    assert slope>0
    dec=t.rewrite(g,v,'y')
    assert 'y' in str(dec)
    first=t.orbit(t.rewrite(g,x,z))
    t.check(first)
    clock=t.rewrite(k,x,first.finish)
    second=replace(first,finish=('*',slope,clock))
    return Round(t.compound(count,t.N),h,first,second,end,slope,offset)


def guess(a,b):
    x,y=a.second,b.second
    return (t.compare(a.count,b.count) or t.compare(x.speed,y.speed)
            or t.compare(t.probe(x,6),t.probe(y,6))
            or t.compare(races.prefix(a.expr,7*b.slope-a.offset)[0],
                         races.prefix(b.expr,7*a.slope-b.offset)[0])
            or t.compare(t.compound(a.finish,t.STATE),t.compound(b.finish,t.STATE)))


def proof(a,b):
    if a.count!=b.count:
        return t.compare(a.count,b.count),'outer count'
    x,y=a.second,b.second
    d,r=place36.relation(x,y)
    if d:
        # For conjugate states the leading coefficient, or an unbounded
        # ratio between distinct powers, decides the height difference.
        return d,'next '+r
    if d is None:
        return None,'clock'
    if a.expr==b.expr or phase36.canonical(a.expr)==phase36.canonical(b.expr):
        return t.compare(t.compound(a.finish,t.STATE),t.compound(b.finish,t.STATE)),'outer power'
    if a.expr[2]!=b.expr[2]:
        return None,'different start'
    if place36.relation(a.first,b.first)[0]!=0:
        return None,'first differs'
    sign,why=tied(a,b)
    if a.finish!=b.finish:
        if sign==0:
            return t.compare(t.compound(a.finish,t.STATE),t.compound(b.finish,t.STATE)),'outer power'
        if why!='restart reserve':return None,'decorated'
    return sign,why


def tied(a,b):
    # Compare a whole round on the same large x. If the states coincide,
    # replace their shared trajectory by a fresh, even larger variable.
    base=t.STATE
    top=t.exp(t.exp(t.pack({-2:1})))
    def split(r):
        _,k,s,y,g=h=races.inner(r.expr)
        def evalxy(v,z):
            if v==X:return base
            if v==Y:return z
            if v==N:return t.N
            if type(v)==int:return t.const(v)
            return t.operate(v[0],evalxy(v[1],z),evalxy(v[2],z))
        def step(z):return evalxy(g,z)
        def finish(z):return evalxy(t.rewrite(r.expr[4],h,Y),z)
        return evalxy(s,None),step,finish,evalxy(k,None)
    u,f,h,i=split(a)
    v,g,j,k=split(b)
    A=a.slope
    B=b.slope
    d=t.operate('-',t.mul(i,t.const(A)),t.mul(k,t.const(B)))
    d=dict(t.nodes[d])
    off=d.pop(0,0)
    if d:
        return t.compare(t.pack(d),t.ZERO),'restart speed'
    if A==B and off%A==0:
        for _ in range(max(0,off//A)):u=f(u)
        for _ in range(max(0,-off//A)):v=g(v)
        for _ in range(2):
            if u==v and f(top)==g(top):
                return t.compare(h(top),j(top)),'released state'
            u,v=f(u),g(v)
    q=7
    _,u,du=races.prefix(a.expr,q*B-a.offset)
    _,v,dv=races.prefix(b.expr,q*A-b.offset)
    R=t.power(base,t.const(20))
    def wins(x,y,d):
        return t.compare(t.tower(max(d,0),x),t.power(t.tower(max(-d,0),t.power(y,R)),R))>0
    if wins(u,v,du-dv):return 1,'restart reserve'
    if wins(v,u,dv-du):return -1,'restart reserve'
    return None,'tied'


def build(k):
    try:
        return compile(finish34.parse(k))
    except ERR:
        return


def compare(a,b):
    try:
        return proof(a,b)
    except ERR:
        return None,'outside'


def install(p):
    from place37 import S,REF,index
    old={}
    for j in REF:
        if 2060*S<=j<2202*S:
            try:
                e=feedback36.reference(j//S,place36.BR) if not j%S and 2064<=j//S<=2162 else finish34.parse(index(j))
                old[j]=compile(e)
            except ERR:pass
    for j,desc in [(2166,'x0^x1'),(2167,'x1^x1'),(2184,'x0^x1'),(2185,'x1^x1')]:
        c='x0^x0' if j<2180 else 'x0'
        q='n' if j<2180 else 'n*n'
        old[j*S]=build(f'iter({q},n,x0 -> iter(({c})-1,x0,x1 -> {desc}))')
    for k,v in p.rank.items():
        if type(v)==tuple and v[0]>=2060*S and k in p.slots[v[0]]:
            old[k]=build(k)
    old[2134000100]=build('iter(n,n,x0 -> iter((2*x0)-1,n,x1 -> n^x1))')
    new={k:a for k in p.todo() if (a:=build(k))}
    order=sorted([*old,*new],key=cmp_to_key(lambda a,b:guess((old if a in old else new)[a],(old if b in old else new)[b])))
    models={**old,**new}
    # Interleave the exceptional references using the counter lemmas.
    row={p.ids[k]:k for k in new}
    # This counter precedes the double-step B orbit (note 68).
    assert order[order.index(row[1717])-1]==2180000400
    order.insert(order.index(row[1717]),2181000000)
    old[2181000000]=None
    for below,above,extra in [(406,2615,[2062000050]),(2572,328,[2063000050]),
                              (None,434,[2182000000,2183000000,
                              2183000001,2183000002,2183000003,2183000004])]:
        pos=order.index(row[above])
        assert order[pos-1]==(row[below] if below else 2181000500)
        order[pos:pos]=extra
        old.update(dict.fromkeys(extra))
    actual=[]
    for j in REF:
        if 2060*S<=j<2202*S:
            actual.append(j)
            actual.extend(p.slots[j])
    for j in sorted(set(actual)-set(old),reverse=True):
        k=actual[actual.index(j)+1]
        pos=order.index(k)
        assert order[pos-1] in old
        order.insert(pos,j)
        old[j]=None
    assert actual==[x for x in order if x in old]
    aliases={2934,1537,1769,781,753,1770,1843,1333,1816,1350,1829,1962,2035,2615}
    for a,b in zip(order,order[1:]):
        if a in old and b in old:continue
        x,y=(p.ids.get(k) for k in (a,b))
        if y in aliases:
            d,method=0,'round identity'
        elif y in (1774,2534) or x==2534:
            d,method=-1,'seed lemma'
        elif a not in models or b not in models:
            d,method=-1,'counter cut'
        else:
            d,method=compare(models[a],models[b])
        assert d in (-1,0),(x,y,a,b,d,method)
        p.edges.append((a,'=' if not d else '<',b,method))
        if b in old:
            assert d
            continue
        start=a if type(a)==int else p.rank[a]
        if not d:
            p.rank[b]=start
        else:
            if type(start)==int:
                anchor=start
                pos=0
            else:
                anchor=start[0]
                pos=p.slots[anchor].index(start[1])+1
            p.slots[anchor].insert(pos,b)
            p.rank[b]=(anchor,b)
