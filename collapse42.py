"""A finite quotient after the second level of a stack recurrence. Note 254."""
from functools import lru_cache

from arithmetic import K
from correlated42 import prefix
from proof37 import homogeneous
from reversal_table import Outside, pack, require
from stack_round42 import split
from supply42 import power
from symbolic import lam
from tier35 import simplify


TRAIL = ((((0,1),0),0),)
NEST = ((0,((0,1),0)),)


def row_two(p):
    """X_2 C_p. The index is exact below 12 and a residue thereafter."""
    if p in (2,4,8):
        return 0,pack(p**p)
    if p==5:
        return 0,p
    return (1,5,9)[p%3],p


def iterate(table,x,k):
    path=[]
    while x not in path:
        if len(path)==k and k<12:
            return x
        require(len(path)<300)
        path.append(x)
        j,p=x
        x=table[p] if j==0 else (j if j==2 else max(0,j-3),p)
    a=path.index(x)
    d=len(path)-a
    require(k<12 or (a<=12 and 12%d==0))
    return path[k if k<a else a+(k-a)%d]


def advance(table):
    result={}
    for p in table:
        j,q=iterate(table,(0,p),p)
        result[p]=(j-1,q) if j else (0,pack(p**q))
    return result


@lru_cache(None)
def tables():
    rows=[{p:row_two(p) for p in range(2,24)}]
    while any(j for j,_ in rows[-1].values()):
        require(len(rows)<=10)
        rows.append(advance(rows[-1]))
    return rows


def code(t,n):
    if t==0:
        return pack(n)
    a,b=(code(u,n) for u in t)
    return pack(b**a)


def product(counts,n):
    k=1
    for t in counts:
        k=pack(k*code(t,n))
    return k


def check(counts,layers,seed,suffix):
    rows=tables()
    # Once every numeral goes to a numeral, the property propagates.
    require(len(rows)+1<=12)
    for n in range(2,len(rows)+1):
        h=product(counts,n)
        if h>=len(rows)+1:
            continue
        j,_=iterate(rows[h-2],(0,code(seed,n)),product(layers,n))
        require(j<=len(suffix))


def prove(t):
    f=simplify(t)
    if not lam(f):
        return
    head,tail=f[0],[]
    while isinstance(head,tuple) and len(head)==2 and homogeneous(head[1]):
        head,y=head
        tail.insert(0,y)
        layers,base=power(head)
        for counts,u,z,extra in split(head):
            if z!=K or extra:
                continue
            if u==NEST and len(tail)>=2 and prefix(t):
                return 'yes','one-wrapper'
            if u==TRAIL:
                try:
                    check(counts,[],y,tail[1:])
                    if prefix(t):
                        return 'yes','finite-collapse'
                except Outside:
                    pass
        if layers:
            for counts,u,z,extra in split(base):
                if z==K and u==TRAIL and not extra:
                    try:
                        check(counts,layers,y,tail[1:])
                        if prefix(t):
                            return 'yes','powered-collapse'
                    except Outside:
                        pass
