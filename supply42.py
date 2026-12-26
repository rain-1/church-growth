"""Rank budgets for hereditary powers, constant stacks and changing arguments.
See note 236. Heights are upper bounds, never tests for nonnumericality.
"""
from collections import Counter

from arithmetic import M, K, I, R
from correlated42 import prefix
from levels41 import factor
from proof37 import homogeneous
from symbolic import app, lam, free, replace
from tier35 import simplify


count = Counter


def power(t):
    xs=[]
    while app(t) and homogeneous(t[0]):
        xs.append(t[0])
        t=t[1]
    return xs,t


def decompose(t):
    """Word in the argument, innermost application first."""
    args=[]
    while app(t):
        t,a=t
        args.append(a)
    return t,args[::-1]


def right(q,end):
    k=0
    while app(q) and q[0]==0:
        k+=1
        q=q[1]
    return k if q==end else 0


def tower(t):
    """Return clock factors, step multiplicity and seed."""
    part=factor(t)
    if part and lam(part[1]):
        k=right(part[1][0],1)
        if k:return part[0],k,part[2]


def rank(a):
    if homogeneous(a):return 0,True
    if a==I:return 0,False
    if lam(a) and not free(a[0]):
        lower=rank(replace(a[0],I))
        if lower:return lower[0]+1,lower[1]


def flat(x):
    return x==I or homogeneous(x)


def enough(spent,offset,pure,word,tail):
    # The required rank before descent is the constructor count + offset.
    # spent counts guaranteed extra operations beyond the constructor count.
    if spent<offset:return False
    if pure and I not in word+tail:return True
    if spent==offset:return False
    return bool(homogeneous((word+tail)[-1]))


def spend(t):
    """Discharge a tower against repeated appends or right-nested diagonals."""
    postfix=[]
    while True:
        part=factor(t)
        if part:
            xs,step,z=part
            h,letters=decompose(step)
            if h==0 and letters and all(a==I or homogeneous(a,1) for a in letters):
                letters=[replace(a,I) for a in letters]
                if r:=drain(z,xs,letters,postfix):
                    return r
            if right(step,0):
                while app(z) and flat(z[1]):
                    # At most one extra operation is needed for K N here.
                    postfix=[z[1]]+postfix
                    z=z[0]
                v=tower(z)
                if v and count(v[0])<=count(xs) and rank(v[2]):
                    extra,pure=rank(v[2])
                    if pure and I not in postfix and len(postfix)>=extra:
                        return 'diagonal-budget'
                return
        if not app(t) or not flat(t[1]):return
        t,arg=t
        postfix.insert(0,arg)


def drain(z,xs,letters,postfix):
    # X receives k words followed by the explicit postfix.
    # Counts in xs and ys are products of positive homogeneous indices.
    possible=[(z,[])]
    while app(z) and flat(z[1]):
        z,a=z
        possible.append((z,[a]+possible[-1][1]))
    for head,initial in possible:
        v=tower(head)
        if v:
            ys,_,a=v
            if count(ys)<=count(xs) and rank(a):
                offset,pure=rank(a)
                spent=len(initial)+len(postfix)+2*(len(letters)-1)
                if enough(spent,offset,pure,initial+letters,postfix):
                    return 'append-budget'
        # First operand supplies the seed of the tower or the function.
        if initial:continue
        first=letters[0]
        u=(head,first)
        if lam(head):
            u=replace(head[0],first)
        if v:=tower(u):
            ys,_,a=v
            if count(ys)<=count(xs) and rank(a):
                offset,pure=rank(a)
                spent=len(postfix)+2*(len(letters)-1)-1
                if enough(spent,offset,pure,letters,postfix):
                    return 'enter-budget'
        if len(letters)==1 and homogeneous(first) and all(map(homogeneous,postfix)):
            ys,builder=power(head)
            if ys and builder==K and count(ys)==count(xs) and postfix:
                return 'constant-entry'
            if r:=peel(head,xs):return r
            if postfix and (r:=peel(u,xs)):return r


def peel(t,xs):
    v=factor(t)
    if not v:return
    ys,step,z=v
    if not homogeneous(z):return
    if step==((0,K),0):
        # The reset height is the index of z, regardless of iteration count.
        if z in xs:return 'constant-reset'
    if lam(step) and count(ys)<=count(xs):
        h,args=decompose(step[0])
        if h==0 and args[-2:]==[I,1] and all(a==I or homogeneous(a,2) for a in args[:-1]):
            return 'last-identity'


def consume(t):
    """An operand supplies an entire second iteration at the top layer."""
    tail=[]
    while app(t):
        if v:=tower(t[0]):
            ys,r,z=v
            if rank(z):
                extra,pure=rank(z)
                xs,g=power(t[1])
                if xs and count(ys)<=count(xs) and lam(g):
                    if (right(g[0],0) and pure and extra<=1 and I not in tail):
                        return 'argument-diagonal'
                    if g[0]==(0,I):
                        word=[I]
                    elif app(g[0]) and g[0][0]==0 and homogeneous(g[0][1],1):
                        word=[M]
                    else:word=[]
                    if word and enough(len(tail)+1,extra,pure,word,tail):
                        return 'argument-append'
        if not flat(t[1]):return
        t,a=t
        tail.insert(0,a)


def paired(t):
    if not app(t):return
    a,b=t
    u,v=tower(a),tower(b)
    if u and v and u[1]==v[1]==1 and count(u[0])==count(v[0]):
        if homogeneous(v[2]) and flat(u[2]):return 'pair-elimination'
    if v and v[1]==1 and homogeneous(v[2]) and app(a) and a[0]==b:
        if a[1]==(replace(b,None,shift=1),):return 'constant-pair'
        if a[1]==((0,replace(b,None,shift=1)),) and v[0]==[v[2]]:
            return 'reversed-pair'
    if u and u[1]==1 and homogeneous(u[2]) and b==(((0,(1,)),0),):
        return 'constant-probe'
    z=factor(t)
    if z and homogeneous(z[2]) and app(z[1]) and z[1][0]==z[1][1]:
        a=z[1][0]
        if app(a) and a[0]==(0,R) and (a[1]==0 or homogeneous(a[1],1)):
            return 'paired-restart'


def opening(b):
    """Check all heights j by the base j=0 and the translation law for j>0."""
    def bound(t,zero):
        # For j>0 the code returns an offset d, denoting height <= j+d.
        if t==0:return 0
        if t==I or homogeneous(t,2):return 0 if zero else -1
        if t==(1,((0,1),)):return 1
        if not app(t):raise ValueError
        x,y=t
        u,v=bound(x,zero),bound(y,zero)
        if x==0 and not zero:
            # R^j P on a value of height <= j+v.
            return max(-1,v-1)
        return max(u-1,v)
    try:
        if bound(b,False)<=0:return bound(b,True)
    except ValueError:
        pass


def descending(t):
    # Peel any additional flat operands and any positive power on the map.
    tail=[]
    while app(t) and flat(t[1]):
        g,arg=t
        leading=a=g
        while True:
            if (v:=factor(a)) and lam(v[1]) and (flat(v[2]) or power(v[2])[1]==I):
                d=opening(v[1][0])
                if d is not None:
                    pure=homogeneous(arg) and 'I' not in tokens(v[1][0])
                    if leading!=a:
                        if pure and d==0 and I not in tail:return 'repeated-descent'
                    elif (len(tail)>=d and pure and I not in tail or
                          len(tail)>d and homogeneous(tail[-1])):
                        return 'argument-descent'
            if not app(a) or not homogeneous(a[0]):break
            a=a[1]
        tail.insert(0,arg)
        t=g


def tokens(t):
    if t==I:yield 'I'
    elif app(t):
        for x in t:yield from tokens(x)


def reset(t):
    p=factor(t)
    if p and p[0]==[M] and p[2]==M and p[1]==(((0,(((0,K),0),)),1),0):
        return 'two-step-reset'
    if app(t) and homogeneous(t[1]) and (p:=factor(t[0])):
        xs,step,seed=p
        if lam(step):
            h,args=decompose(step[0])
            ys,op=power(seed)
            if h==1 and len(args)>=2 and set(args)=={0} and op==R and ys and count(ys)<=count(xs):
                return 'repeated-operand'


def prove(t):
    f=simplify(t)
    if not lam(f):return
    for rule in (paired,spend,consume,descending,reset):
        if (why:=rule(f[0])) and prefix(t):
            return 'yes',why
