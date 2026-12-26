"""Rank of a composition word. Positive powers and application. Note 234."""
from collections import Counter
from functools import lru_cache

from negative42 import atom, observe
from proof37 import homogeneous
from symbolic import D, I, K, app, free, lam, replace
from tier35 import simplify


class Outside(Exception):
    pass


def rank(t, exact=None):
    """Rank bound on positive inputs, or exact rank at one positive input.

    The oldest environment entry is always the input numeral. None marks a
    binder whose absence a word factor must prove. An unknown rank gives
    no information, in particular no evidence of non-numericality.
    """
    if exact is not None and exact<=0:
        raise ValueError
    fuel=1500

    def tick():
        nonlocal fuel
        fuel-=1
        if fuel<0:
            raise Outside

    def iteration(f,z,env):
        if not lam(f):
            raise Outside
        if exact is not None:
            for _ in range(exact):
                z=word(f[0],(z,)+env)
            return z
        # The input numeral iterates f at least once.
        z=word(f[0],(z,)+env)
        for _ in range(3):
            y=word(f[0],(z,)+env)
            if y<=z:
                return z
            z=y
        raise Outside

    @lru_cache(maxsize=1500)
    def word(u,env):
        tick()
        if type(u)==int:
            if env[u] is None:
                raise Outside
            return env[u]
        if app(u):
            a,b=u
            r=word(b,env)
            if lam(a):
                try:
                    return word(a[0],(r,)+env)
                except Outside:
                    pass
            if app(a) and type(a[0])==int and a[0]==len(env)-1:
                try:
                    return iteration(a[1],r,env)
                except Outside:
                    pass
            return max(word(a,env)-1,r)
        if type(atom(u))==int:
            return 0
        # Factor an outer fixed composition prefix, with its own rank.
        b=u[0]
        if app(b) and not free(b[0]):
            h=word(b[0],(None,)+env)
            if b[1]==0:
                return h
            return max(h,word((b[1],),env))
        if not lam(b):
            raise Outside
        # Under λx y, read a chain of operators on y.
        b=b[0]
        fixed=[]
        keep=False
        ext=(None,None)+env
        while app(b):
            g,b=b
            if g==1:
                keep=True
            elif app(g) and g[0]==1:
                fixed.append(word(g[1],ext))
            else:
                fixed.append(word(g,ext))
        if b!=0 or not keep:
            raise Outside
        return 1+max(fixed,default=-1)

    try:
        if lam(t):
            return word(t[0],(0,))
    except (Outside,RecursionError):
        pass
    finally:
        word.cache_clear()

ZERO=(I,)
R=(((0,1),),)
KR=(1,)
RR=((0,1),)


def numeric(t):
    if homogeneous(t) or type(atom(t))==int:
        return True
    if lam(t) and app(t[0]) and t[0][1]==0 and not free(t[0][0]):
        return numeric(replace(t[0][0],I))
    return app(t) and numeric(t[0]) and numeric(t[1])


def power(t):
    """Peel positive numeral clocks, preserving all factor multiplicities."""
    counts=Counter()
    while app(t) and homogeneous(t[0]):
        counts[t[0]]+=1
        t=t[1]
    return counts,t


def letters(op):
    """Read H a b = a u1 ... ur, with a=1 and b=0 in each operand."""
    if not (lam(op) and lam(op[0])):
        return ()
    b=op[0][0]
    ws=[]
    while app(b):
        ws.append(b[1])
        b=b[0]
    return tuple(reversed(ws)) if b==1 else ()


def spine(t):
    """Analyze the two arguments in H^[k] a b. A bare H has count one."""
    if not (app(t) and app(t[0])):
        return
    (v,a),b=t
    k,op=power(v)
    if not k and not numeric(b):return
    seq=letters(op)
    h,pre=power(a)
    if seq==(RR,) and a==v and numeric(b):
        return 'reverse-word'

    if seq==(KR,) and pre==D and h>=k:
        if numeric(b) or (b==ZERO and h==k):
            return 'paired-pop'

    if seq and seq[0]==0:
        # Each iteration appends another identical block of arguments.
        body=seq[1:]
        if all(x==0 or x==((1,0),) or homogeneous(x,2) or type(atom(x))==int for x in body):
            if numeric(b) and (numeric(a) or a in (I,v) or pre==D):
                return 'positive-word'
        if body==(0,) and pre==K and h==k and (numeric(b) or b==ZERO):
            return 'paired-pop'
        if a==v and body==(KR,0) and numeric(b):
            return 'alternating-word'

    if seq and seq[0]==KR and len(seq)>=2:
        # Unwind stashed arguments at successively smaller K-heights.
        body=seq[1:]
        if all(x==0 for x in body) and numeric(b):
            if a==I or numeric(a) or (pre==D and h>=k):
                return 'descending-word'
            if len(body)==1 and (a==v or a==(v,v)):
                return 'double-descent'

    if op==((((1,KR),1),),) and a==D and b==(1,):
        return 'fixed-probe'

    if lam(op) and lam(op[0]) and a==(1,):
        step=op[0][0]
        if step==((0,1),0) and b in ((((1,1),),),(((0,0),0),)):
            return 'self-probe'
        if step==((2,0),1) and b==((0,I),) and k==Counter([0]):
            return 'identity-probe'
        copies=0
        while app(step) and step[1]==1:
            step=step[0]
            copies+=1
        if step==0 and copies and copies%2==0 and (b==R or b==0):
            return 'even-probe'

    if a==I and b==ZERO and lam(op) and lam(op[0]) and lam(op[0][0]):
        x=op[0][0][0]
        if app(x) and x[0]==(2,1) and x[1]==(1,):
            return 'zero-probe'

    if numeric(b) and app(v):
        # Three arguments to the powered operator.
        g,j=v
        q,y=power(g)
        seq=letters(y)
        if (q and g==j and seq==(0,0)
                and lam(a) and not free(a[0]) and numeric(replace(a[0],I))):
            return 'even-duplication'
        if q and seq==(0,ZERO) and q==Counter([j]) and a==K:
            return 'zero-countdown'
        if (q and len(seq)>1 and seq[0]==KR
                and all(x in (0,I) for x in seq[1:])
                and numeric(j) and a==I):
            return 'identity-descent'


def countdown(t):
    if not (app(t) and t[1]==0):return
    k,op=power(t[0])
    if k!=Counter([0]):return
    if not lam(op):return
    g=op[0]
    if app(g) and homogeneous(g[0],1):
        g=g[1]
        if lam(g) and lam(g[0]) and g[0][0] in (((2,D),KR),(((2,K),0),0)):
            return 'countdown'
    if lam(g) and g[0]==(((1,R),I),I):
        return 'countdown-R'


def square(t):
    if not app(t) or t[1]!=0 or not app(t[0]):
        return
    (v,a)=t[0]
    k,op=power(v)
    if a==D and app(v):
        q,x=power(v[0])
        if q and x==(((0,(0,(2,))),),) and v[1]==0:
            return 'double-constant'
    if k and op==D and app(a):
        u,z=power(a)
        if u and letters(z)==(RR,):
            return 'reverse-square'


def rules(b):
    ans=spine(b) or countdown(b) or square(b)
    if ans:return ans
    if app(b) and numeric(b[1]):
        k,op=power(b[0])
        if k and spine((op,0)) in ('reverse-word','double-descent','paired-pop',
                                    'positive-word','descending-word','alternating-word'):
            # Check that the proof works for arbitrary positive input.
            return 'iterated-word'


def prove(t):
    for f in dict.fromkeys((simplify(t),t)):
        if not lam(f):continue
        reason=rules(f[0])
        if reason and type(observe(t,0,budget=4096)) is int:
            return 'yes',reason
        if rank(f)==0 and type(observe(t,0,budget=4096)) is int:
            return 'yes','rank-zero'
        for n in range(1,6):
            if rank(f,n):
                return 'no','positive-rank',n
