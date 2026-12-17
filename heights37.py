"""Lift an orbit proof through a second tower. See note 67."""
from dataclasses import replace
import finish34
import place36
import towers as t
import runs37


def layers(e):
    _,count,seed,w,body=e
    g=t.rewrite(body,w,'x')
    assert t.height(g)>0
    runs37.valid(g)
    assert t.compare(t.compound(g,t.N),t.N)>0
    loop,=set(t.loops(count))
    assert seed=='n' or seed==loop
    factor=t.rewrite(count,loop,1)
    def product(v):
        if type(v)!=tuple:return v in ('n',1)
        return v[0]=='*' and product(v[1]) and product(v[2])
    assert product(factor) and str(count).count(str(loop))==1
    a=t.orbit(count)
    t.check(a)
    return replace(a,finish=('*',t.height(g),a.finish))


def compare(a,b):
    u,v=layers(a),layers(b)
    d,r=place36.relation(u,v)
    if d:return d,'clock '+r
    if d==0 and a[2]==b[2]=='n' and a[1]==b[1]:
        # Equal counters, compare uniform steps starting from n.
        g,h=[t.rewrite(e[4],e[3],'x') for e in (a,b)]
        x,y=[t.Orbit(f,'n',t.N,0,'x') for f in (g,h)]
        assert t.height(g)==t.height(h)
        for f in (x,y):t.check(f)
        d,r=place36.relation(x,y)
        if d is not None:return d,'uniform '+r
    return None,'seed'


def install(c):
    from place37 import S,index,ERR
    p=c.p
    c.same(2036.000001,2492)
    # Chains suggested by comparing effective height, then initial orbits.
    for j,groups in [
        (2024,[2342,2503,2433]),(2026,[125]),(2027,[2465,124]),
        (2027.000001,[2466]),(2028,[(2146,2467)]),
        (2030,[(2442,2443),2441]),(2030.000001,[2446]),
        (2031,[2445,2444]),(2031.000001,[(2138,2447)]),
        (2032,[2118,(2506,2507),2505]),(2032.000001,[2491]),
        (2032.000002,[2406]),(2034,[2510,79]),
        (2035,[247,(2430,2435),2113,2509]),(2036,[2508]),
        (2036.000001,[2407,2451,242]),(2037,[2434,2393]),
        (2039,[2511,2493]),(2039.000001,[2408,2394]),
        (2040,[2110,2810,2389,2752,2427])]:
        c.after(j,*groups,rule='height ledger')
    order=[]
    from place37 import REF
    for j in REF:
        if 2024*S<=j<=2040*S:
            order.append(j)
            order.extend(p.slots[j])
    for a,b in zip(order,order[1:]):
        if type(a)==type(b)==int:continue
        try:
            d,r=compare(*(finish34.parse(index(k) if type(k)==int else k) for k in (a,b)))
        except ERR:continue
        if d is not None:
            assert d==-1,(a,b,d,r)
            p.edges.append((a,'<',b,r))
