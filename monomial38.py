"""Elimination of monomial loops via geometric sums, see note 227."""
from fractions import Fraction

import scale as m
import place36
import towers as t


def factors(body,x):
    """Return A, d such that body(x) = A x^d on the positive tail."""
    if body==x:
        return m.ONE,m.ONE
    if type(body)!=tuple or x not in str(body):
        return place36.finite(body),()
    op,a,b=body
    c,p=factors(a,x)
    if op=='*':
        d,q=factors(b,x)
        return m.mul(c,d),m.add(p,q)
    if op=='^' and x not in str(b):
        q=place36.finite(b)
        return m.power(c,q),m.mul(p,q)
    raise m.Unknown


def eliminate(e):
    if type(e)!=tuple:
        return place36.finite(e)
    if e[0]!='iter':
        op,a,b=e
        return {'^':m.power,'+':m.add,'*':m.mul,'-':m.sub}[op](eliminate(a),eliminate(b))
    _,k,z,x,g=e
    n,s=eliminate(k),eliminate(z)
    if g in (('+',x,1),('+',1,x)):
        return m.add(s,n)
    a,d=factors(g,x)
    if d==m.ONE:
        return m.mul(s,m.power(a,n))
    q=m.power(d,n)
    u=m.power(s,q)
    if a==m.ONE:
        return u
    r=m.scalar(d)
    if r is None or r<2:
        raise m.Unknown
    return m.mul(u,m.power(a,m.times(m.sub(q,m.ONE),Fraction(1,r-1))))


def flat(e):
    """Turn a composite orbit with the same step into an ordinary orbit.

    The step may appear in a suffix or as the first state of the next run.
    Work with the canonical tree, never a few matching numerical samples.
    """
    import phase36
    clock,seed,body=phase36.concat(e)
    offset=dict(t.nodes[clock]).get(t.ZERO,0)
    a=t.Orbit(body,seed,t.plus(clock,t.const(-offset)),offset,'x')
    t.check(a)
    return a
