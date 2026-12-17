"""Piecewise exponential orbits. See note 67."""
from dataclasses import dataclass
import finish34
import phase36
import towers as t


def constant(k):
    d=dict(t.nodes[k])
    v=d.pop(0,0)
    return v if not d else None


def clock(k):
    a=t.compound(k,t.N)
    assert t.compare(a, t.ZERO)>0
    return a


def valid(step):
    c=t.cost(step)
    assert t.compare(t.mul(c,c),t.D)<0
    assert t.height(step)>=0


def run(e):
    if type(e)!=tuple or not list(t.loops(e)):
        return t.compound(e,t.N),()
    if e[0]=='iter':
        _,k,z,x,g=e
        w=clock(k)
        step=t.rewrite(g,x,'x')
        assert t.height(step)>0
    else:
        z,=set(t.loops(e))
        step=t.rewrite(e,z,'x')
        w=t.ONE
    valid(step)
    seed,rest=run(z)
    if rest and t.compound(rest[-1][0],t.STATE)==t.compound(step,t.STATE):
        w=t.plus(w,rest[-1][1])
        rest=rest[:-1]
    if not rest:
        assert t.compare(t.compound(step,seed),t.N)>=0
    return seed,(*rest,(step,w))


def plain(a):
    seed=t.compound(a.seed,t.N)
    runs=[(a.step,t.plus(a.clock,t.const(a.offset)))]
    if a.finish!='x':
        runs.append((a.finish,t.ONE))
    return seed,tuple(runs)


def layers(s):
    total=t.ZERO
    for g,c in s:
        total=t.plus(total,t.mul(t.const(t.height(g)),c))
    return total


def trim(s):
    return [(g,c) for g,c in s if c!=t.ZERO]


def advance(g,x,k):
    for _ in range(k):
        x=t.compound(g,x)
    return x


def cancel(u,a,v,b):
    # Exact common trajectory, then a fresh formal variable dominating
    # all finite-height n-powers once a common diverging count is removed.
    while a or b:
        if a and (k:=constant(a[0][1])) is not None:
            assert 0<=k<=20
            u=advance(a.pop(0)[0],u,k)
        elif b and (k:=constant(b[0][1])) is not None:
            assert 0<=k<=20
            v=advance(b.pop(0)[0],v,k)
        elif u==v and a and b and t.compound(a[0][0],t.STATE)==t.compound(b[0][0],t.STATE):
            q=min(a[0][1],b[0][1],key=Order)
            for side in a,b:
                g,c=side[0]
                side[0]=g,t.operate('-',c,q)
            u=v=t.STATE
        else:
            break
    return u,a,v,b


class Order:
    def __init__(self,k):
        self.k=k
    def __lt__(self,o):
        return t.compare(self.k,o.k)<0


def compare_runs(left,right):
    u,a,v,b=cancel(left[0],list(left[1]),right[0],list(right[1]))
    if not a or not b:
        if not a and not b:
            return t.compare(u,v),'cancel'
        # After a common orbit each value is fixed-height in the same variable.
        return (1 if a else -1),'extra run'
    d=t.operate('-',layers(a),layers(b))
    if constant(d) is None:
        return t.compare(d,t.ZERO),'remaining layers'
    if t.height(a[0][0])==t.height(b[0][0]) and a[0][1]==b[0][1]:
        # Equal prefix after the first step, or identical states after one
        # update from different seeds. The rest can be cancelled recursively.
        g,k=a[0]
        h,_=b[0]
        x,y=t.compound(g,u),t.compound(h,v)
        if x==y and t.compound(g,t.STATE)==t.compound(h,t.STATE):
            k=t.operate('-',k,t.ONE)
            return compare_runs((x,[(g,k),*a[1:]]),(y,[(h,k),*b[1:]]))
    return reserve(u,a[0][0],layers(a),v,b[0][0],layers(b))


def reserve(u,g,l,v,h,r):
    for k in (6,9):
        x,y=advance(g,u,k),advance(h,v,k)
        if min(t.compare(z,t.D) for z in (x,y))<0:
            continue
        delta=t.operate('-',l,r)
        if constant(delta) is None:
            return t.compare(delta,t.ZERO),'height'
        d=constant(delta)-k*(t.height(g)-t.height(h))
        def wins(x,y,d):
            return t.compare(t.tower(max(d,0),x),t.power(t.tower(max(-d,0),t.power(y,t.D)),t.D))>0
        if wins(x,y,d):
            return 1,'switch reserve'
        if wins(y,x,-d):
            return -1,'switch reserve'
    return None,'close'


def model(k,orbit=None):
    if orbit:
        return plain(orbit),None
    e=finish34.parse(k)
    try:
        u,a=run(e)
        assert a and constant(a[0][1]) is None
        return (u,a),None
    except (AssertionError,ValueError,KeyError,TypeError,IndexError):
        pass
    a=phase36.model(k)
    if a:
        return None,a


def compare(a,b):
    if a[0] and b[0]:
        return compare_runs(a[0],b[0])
    def first(m):
        if m[0]:
            u,r=m[0]
            return u,r[0][0],layers(r)
        p=m[1]
        return t.compound(p.start.seed,t.N),p.start.step,p.layers
    return reserve(*first(a),*first(b))
