"""Independent arithmetic evaluator for the 39-bit late failure (note 86)."""
from functools import cache
import sys

PROGRAM='000101011001011000000110110001100011010'


def trace(n,cap=64,mod=12):
    assert n>=2 and cap>=4 and mod in (2,6,12)
    def pack(k):return k if k<cap else cap+(k-cap)%mod

    m=(-1,pack(n))
    seed=(0,1)
    @cache
    def apply(i,k,arg):
        j,r=arg
        if i==-1:
            if j==-1:return -1,pack(r**k)
            if j==0:return seed
            return j,pack(r*k)
        if not i:return m
        seen={}
        child=i-1,1
        for a in range(cap+mod+1):
            if a==k and k<cap:return arg
            if arg in seen:
                start=seen[arg]
                period=a-start
                if k<cap or (start<=cap and mod%period==0):
                    return list(seen)[start+(k-start)%period]
                raise ValueError('period not certified')
            seen[arg]=a
            arg=apply(*arg,child)
        raise ValueError('orbit too long')

    xs=[seed]
    for _ in range(n):xs.append(apply(n,1,xs[-1]))
    xs.append(apply(*xs[-1],m))
    apply.cache_clear()
    return xs


def period(n,h):
    """Return time of M for X_h. Jump the eventual cycle in the level."""
    if n<2 or h<1:raise ValueError
    if n==2:return h+1
    k=2
    while k<=h and (n-2)%k==0:k+=1
    if k>h:return h+1
    return k-(k-h-1)%((n-2)%k)


def succeeds(n,depth,copies):
    if copies<1:raise ValueError
    distance=(1-copies)%period(n,depth)
    if distance!=1:return distance in (0,2)
    # The predecessor of M is B_0 until the first return time reset.
    if n==2:return True
    m=2
    while m<=depth and not (n-2)%m:m+=1
    return m>depth or (n-2)%m!=m-1


def diagonal(n):
    """The exact domain of numeral outputs of PROGRAM."""
    if n<0:raise ValueError
    if n<=2:return True
    m=2
    while not (n-2)%m:m+=1
    return m-((m-4)%((n-2)%m))<=4


def density_bounds(cut):
    """Exact rational bounds on the density of nonnumerical outputs."""
    from math import lcm
    from fractions import Fraction
    if cut<2:raise ValueError
    total=Fraction()
    old=1
    for m in range(2,cut+1):
        new=lcm(old,m)
        bad=sum((j*old)%m<=m-4 for j in range(1,new//old))
        total+=Fraction(bad,new)
        old=new
    return total,total+Fraction(1,old)


if __name__=='__main__':
    print([n for n in range(int(sys.argv[1])+1) if not diagonal(n)])
