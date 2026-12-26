"""Intervals of admissible iterates at awkward cuts of the 37-bit atlas."""
from dataclasses import replace
from fractions import Fraction

import finish34
import place36
import runs37
import towers as t


S=10**10
N,X='n','x'
F=('^',X,X)
E=('^',N,X)


def height(k):
    """Layer count up to a bounded error (log n on the constant start)."""
    if k==816*S+1:
        return t.mul(t.N,t.const(Fraction(3,2)))
    if k==816*S+10000:
        return t.mul(t.N,t.const(2))
    if k in (1327*S+5000000000+i for i in (3,4,5)):
        return t.mul(t.mul(t.N,t.N),t.const(Fraction(1,2)))
    if k==1608*S or k==1608*S+1 or k in (1609*S,1610*S):
        return t.mul(t.power(t.N,t.N),t.const(Fraction(1,2)))


def normalized(k,s):
    if k==453*S+500000:
        a=t.Orbit(E,N,t.N,-2,('*',N,X))
    else:
        a=t.orbit(finish34.parse(s.replace('(1+1)','2')))
    # Multipliers on exit need not be n-powers. Only the repeated step
    # and the starting point participate in the conjugacy relation.
    t.check(replace(a,finish='x'))
    assert t.height(a.finish)>=0
    c=t.cost(a.finish)
    assert t.compare(t.mul(c,c),t.D)<0
    t.compound(a.finish,t.STATE)
    return a


def endpoints(s):
    """Sandwich the state after one step on a constant seed."""
    a=t.orbit(finish34.parse(s.replace('(1+1)','2')))
    assert a.seed==2 and a.step==('^',X,('^',N,X))
    # n^(2n) < 2^(n^2) < n^(n^2-n) eventually.
    seeds=(('^',N,('*',2,N)),('^',N,('*',N,('-',N,1))))
    low,high=[replace(a,seed=z,offset=a.offset-1) for z in seeds]
    t.check(low)
    t.check(high)
    return low,high


def layers(w):
    return runs37.layers(w[0][1]) if w[0] else w[1].layers


def compare(a,b):
    # The certificate uses opposite endpoints of intervals. A special
    # layer count alone only works with a growing difference.
    l,h,u=a
    r,s,v=b
    if u is not None and v is not None:
        z=t.operate('-',u,v)
        if runs37.constant(z) is None:
            return t.compare(z,t.ZERO),'layer gap'
    if l and s and place36.relation(l,s)[0]==1:
        return 1,'lower endpoint'
    if h and r and place36.relation(h,r)[0]==-1:
        return -1,'upper endpoint'
    if l and l==h and r and r==s:
        return place36.relation(l,r)
