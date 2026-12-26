"""Match repeated steps and compare a parameter held for one block. Note 230."""
from collections import Counter
from functools import cache
from itertools import product

from finish34 import parse
import towers as T

N,X,Y,V='n','x0','x1','#'


def need(condition):
    if not condition:
        raise ValueError


def tag(e,kind):
    return type(e)==tuple and e[0]==kind


def sub(e,x,z):
    if type(e)!=tuple:
        return z if e==x else e
    return (e[0],*(sub(v,x,z) for v in e[1:]))


def has(e,x):
    if type(e)!=tuple:
        return x==e
    return any(has(a,x) for a in e[1:])


def literal(n):
    return (((),n),) if n else ()


def add(a,b):
    d=Counter(dict(a))
    d.update(dict(b))
    return tuple(sorted(((k,v) for k,v in d.items() if v),key=repr))


def mul(a,b):
    need(len(a)*len(b)<=128)
    d=Counter()
    for (u,m),(v,n) in product(a,b):
        d[tuple(sorted(u+v,key=repr))]+=m*n
    return add((),d.items())


def poly(e):
    if type(e)==int:
        return literal(e)
    if type(e)==tuple and e[0] in ('+','-','*'):
        op,x,y=e
        a,b=poly(x),poly(y)
        if op=='-':
            b=mul(literal(-1),b)
        return mul(a,b) if op=='*' else add(a,b)
    return (((e,),1),)


def run(body,k,z):
    # A stand-alone initial application need not be marked as a run.
    if tag(z,'run') and z[1]==body:
        return 'run',body,add(k,z[2]),z[3]
    if tag(z,'^') and body==('^',z[1],V):
        return run(body,add(k,literal(1)),z[2])
    if tag(z,'^') and z[1]==z[2] and body==('^',V,V):
        return run(body,add(k,literal(1)),z[1])
    return 'run',body,k,z


def form(e,env=()):
    if type(e)!=tuple:
        need(type(e)==int or e==N or e in env)
        return e
    if e[0]!='iter':
        op,u,v=e
        a,b=form(u,env),form(v,env)
        if op=='^' and tag(b,'run') and b[1]==('^',a,V):
            return run(b[1],add(b[2],literal(1)),b[3])
        return op,a,b
    _,count,z,x,g=e
    need(x in (X,Y) and x not in env)
    k=poly(form(count,env))
    z=form(z,env)
    if contains_loop(g):
        # Keep the outer binder. No substitution into a nested run.
        return 'loop',k,z,x,form(g,env+(x,))
    form(g,env+(x,))  # check scope
    b=sub(g,x,V)
    copies=1
    while tag(b,'^') and tag(b[2],'^') and b[1]==b[2][1] and not has(b[1],V):
        copies+=1
        b=b[2]
    if copies>1 and b[2]!=V:
        b,copies=sub(g,x,V),1
    return run(b,mul(k,literal(copies)),z)


def contains_loop(e):
    return type(e)==tuple and (e[0]=='iter' or any(map(contains_loop,e[1:])))


def positive(e,env):
    if type(e)!=tuple:
        return e in env
    return e[0] in ('*','^') and all(positive(a,env) for a in e[1:])


def long(k):
    # All accepted clocks tend to infinity. Permit a fixed offset.
    if type(k)==tuple and k[0]=='-' and type(k[2])==int and k[2]>=0:
        k=k[1]
    return positive(k,(N,))


def block(e):
    """Strict bounds from replacing a block's parameter by n or by state."""
    _,t,z,x,row=e
    need(z==N and x==X and long(t))
    _,k,start,y,g=row
    need(e[0]==row[0]=='iter' and start==X and y==Y and long(k))
    need(positive(g,(N,X,Y)) and has(g,Y) and has(g,X))
    # Every occurrence lies under a product/power of values >= n.
    bounds=[]
    for replacement in (N,Y):
        body=sub(g,X,replacement)
        flat=('iter',('*',t,k),N,Y,body)
        grouped=('iter',t,N,X,('iter',k,X,Y,body))
        bounds.append((form(flat),form(grouped)))
    return tuple(bounds)


def close(x,y):
    # Applying F once at the end beats an application of an inner base
    # frozen to the entry value. Moving it to the start is exact.
    _,t,z,u,row=x
    need(x[0]=='iter' and long(t) and z==N and u==X)
    op,a,it=row
    need(op=='^' and a==X and tag(it,'iter'))
    _,k,s,b,g=it
    need(long(k) and s==X and b==Y and g==('^',Y,Y))
    high=('iter',t,N,X,('iter',k,('^',X,X),Y,g))
    return form(high)==form(y)


def exit_power(x,y):
    # A growing base in the last step of every block versus n with
    # an extra power at exit. One full block outgrows any fixed tree.
    op,h,d=x
    need(op=='^' and positive(d,(N,)))
    _,t,z,u,row=h
    need(h[0]=='iter' and long(t) and z==N and u==X)
    _,k,s,b,g=row
    need(row[0]=='iter' and k==X and s==X and b==Y and g==('^',N,Y))
    high=('iter',t,N,X,('^',X,('iter',('-',X,1),X,Y,g)))
    return form(high)==form(y)


@cache
def simple(e):
    a=T.orbit(e)
    T.check(a)
    need(T.clock(a)==1)
    return a


def scaled(x,y):
    a,b=simple(x),simple(y)
    need(a.clock==b.clock and -4<=a.offset<=4 and -4<=b.offset<=4)
    for i,j in product(range(3),repeat=2):
        u,v=T.prefix(a,i),T.prefix(b,j)
        for k in ('n',('*',N,N),('^',N,N)):
            for c in ('n',k):
                phi=('*',c,('^','x',k))
                if T.compound(phi,u)!=v:continue
                p=T.compound(phi,T.STATE)
                if T.compound(phi,T.advance(a,T.STATE,1))!=T.advance(b,p,1):continue
                # Leave enough final steps to absorb both negative offsets.
                r=4+max(i,j)
                d=T.compare(T.end(a,T.STATE,r-i),T.end(b,p,r-j))
                return d,'scaled conjugate'


@cache
def tree(s):
    if s=='tower(n,3*n-1)':
        s='iter(3*n-2,n,x0 -> n^x0)'
    return parse(s)


def compare(a,b):
    """Return sign and justification, or decline unsupported comparisons."""
    try:
        x,y=tree(a),tree(b)
        fx,fy=form(x),form(y)
    except (AssertionError,ValueError,SyntaxError,KeyError,AttributeError,TypeError):
        return
    if fx==fy:
        return 0,'identical runs'
    for u,v,fv,d in ((x,y,fy,1),(y,x,fx,-1)):
        try:
            lo,hi=block(u)
            if fv in lo:return d,'frozen above fixed'
            if fv in hi:return -d,'frozen below moving'
        except (ValueError,TypeError):
            pass
        try:
            if exit_power(u,v):return -d,'growing exit base'
        except (ValueError,TypeError):
            pass
        try:
            if close(u,v):return -d,'last self-power'
        except (ValueError,TypeError):
            pass
        try:
            if result:=scaled(u,v):return d*result[0],result[1]
        except (AssertionError,ValueError,TypeError,KeyError,IndexError):
            pass


def install(c,index,scale):
    """Reuse exact aliases globally, then narrow intervals at their open edges."""
    def key(k):
        if type(k)==int and k<452*scale:
            return
        try:
            return form(tree(index(k)))
        except (AssertionError,ValueError,SyntaxError,KeyError,AttributeError,TypeError):
            return

    known={}
    for j in c.order:
        if (v:=key(j)) is not None:
            assert known.setdefault(v,j)==j
    for k in c.todo():
        v=key(k)
        if v in known:
            c.rank[k]=known[v]
            c.edges.append((k,'=',known[v],'identical runs'))
            continue
        if k not in c.bounds:continue
        lo,left,hi,right=c.bounds[k]
        if lo is None or hi is None:continue
        i,j=c.order.index(lo),c.order.index(hi)
        if j-i>20:continue
        for p in range(i+1,j):
            a=c.order[p]
            if result:=compare(index(k),index(a)):
                d,why=result
                if d==0:
                    c.rank[k]=a
                    c.edges.append((k,'=',a,why))
                    break
                if d>0:
                    i,lo,left=p,a,why
                else:
                    j,hi,right=p,a,why
                    break
        if k in c.rank:continue
        c.bounds[k]=lo,left,hi,right
        if i+1==j:
            c.order.insert(j,k)
            c.rank[k]=k
            if v is not None:known[v]=k
            c.edges.extend(((lo,'<',k,left),(k,'<',hi,right)))
