"""Exact clocks and saturation rules for constant stacks. See note 249."""
from arithmetic import I, Z, K, KM
from correlated42 import prefix
from levels41 import factor
from proof37 import homogeneous
from symbolic import app, lam, replace
from tier35 import simplify


def split(t):
    tail = []
    while app(t):
        if part:=factor(t):
            yield *part,tuple(reversed(tail))
        tail.append(t[1])
        t = t[0]


def staircase(u,z,tail):
    # H a b = a (K b) b W, W a nonempty word on I and zero.
    if not lam(u) or (z!=I and not homogeneous(z)):
        return
    b = u[0]
    word = []
    while app(b) and b[1] in (I,Z):
        word.append(b[1])
        b = b[0]
    if not word or b!=((1,(1,)),0) or not tail or not homogeneous(tail[0]):
        return
    end = I
    for letter in reversed(word):
        end = letter if end==I else I
    if (len(tail)==1 and end==Z) or (end==I and len(tail)>1
                                    and all(map(homogeneous,tail[1:]))):
        return 'staircase'


def modular(counts,u,z,tail):
    # G a = a (a K Y). After entering M the period is n+1.
    if any(c!=0 for c in counts) or not all(map(homogeneous,tail)):
        return
    if u not in ((0,((0,K),1)),(0,((0,K),0))):
        return
    if z==I and u[1][1]==1:
        delay=2
    elif z==KM:
        delay=1
    elif z==0:
        delay=0
    else:
        return
    # Position zero is M, position -1 is K M.
    residue=(-1)**len(counts)-delay
    if residue<=0 and len(tail)>=-residue:
        return 'minus-one-clock'


def clocks(counts,u,z,tail):
    # k >= 2. First step pushes k constants. k-1 subsequent pops.
    if (z==K and len(counts)==1 and app(u) and u[0]==(replace(counts[0],None,shift=1),0)
            and homogeneous(u[1],1)):
        if tail and all(map(homogeneous,tail)):
            return 'push-then-pop'
    # m = p^p. First step pushes m constants over I.
    if (app(u) and u[0]==((0,0),K) and (u[1]==I or
            app(u[1]) and homogeneous(u[1][0],1) and u[1][1]==I)
            and homogeneous(z) and (z,z) in counts and not tail):
        return 'triple-pop'
    # H a b = b a b K Z. A probe K Z appends one Z per step.
    if len(counts)==1 and z==counts[0] and tail==(K,Z) and u==(((((0,1),0),K),Z),):
        return 'constant-probe'


def k_word(counts,u,z,tail):
    if z!=0 or not all(map(homogeneous,tail)):
        return
    # H a b = a K b b. The last step supplies two numerical operands.
    if u==((((1,K),0),0),) and all(c==0 for c in counts) and len(tail)>=2:
        return 'double-feed'
    # H a b = a K b. After n+2 steps the state is K.
    # Require k>=n^2 and k=n modulo 2.
    if u==(((1,K),0),) and len(tail)>=2 and (len(counts)>1 or counts[0]!=0):
        return 'alternating-k'


def identity(u,z,tail):
    if z!=I or len(tail)!=1 or not homogeneous(tail[0]):
        return
    # X' b = b X (K (C_p X)), with a probe count of the same parity.
    if lam(u) and app(u[0]) and u[0][0]==(0,1) and lam(u[0][1]):
        v = u[0][1][0]
        if app(v) and v[1]==2 and homogeneous(v[0],3):
            return 'paired-probes'
    # X' b = X (lambda c. b (K c)) X.
    if u==(((1,((1,(1,)),)),1),):
        return 'staircase-self'
    # X' b = b (X (K (K X))) b.
    if u==(((0,(1,((3,),))),0),):
        return 'double-constant'


def reset(counts,u,z,tail):
    if tail or not homogeneous(z):
        return
    # H a b = a (a (R P) (K b)). Exactly p steps from C_p.
    if len(counts)==1 and z==counts[0] and lam(u) and app(u[0]) and u[0][0]==1:
        body = u[0][1]
        if app(body) and body[1]==(1,) and app(body[0]) and body[0][0]==1:
            r = body[0][1]
            if lam(r) and app(r[0]) and r[0][0]==0 and homogeneous(r[0][1],3):
                return 'shrinking-word'
    # H a = a (lambda b. b a b) (a K).
    if u==((0,(((0,1),0),)),(0,K)):
        return 'paired-reset'


def bounded(t,n):
    if t==0:
        return n
    a,b = (bounded(s,n) for s in t)
    if a>512 or b.bit_length()*a>4096:
        raise OverflowError
    return b**a


def cycle(counts,u,z,tail):
    # H a = a^[m] K. At step 2 the depth over K is m p^m.
    if not (tail==(I,) and homogeneous(z) and app(u) and u[1]==K
            and app(u[0]) and u[0][1]==0 and homogeneous(u[0][0],1)):
        return
    for n in range(2,11):
        try:
            p = bounded(z,n)
            m = bounded(replace(u[0][0],I),n)
            d = 1
            for c in counts:
                d *= bounded(c,n)
            if m>512 or p.bit_length()*m>4096:
                raise OverflowError
        except OverflowError:
            return
        delta = d-2-m*p**m
        if delta<0 or delta%(m+1):
            return 'no','stack-period',n


def prove(t):
    f = simplify(t)
    if not lam(f):
        return
    for counts,u,z,tail in split(f[0]):
        if failure:=cycle(counts,u,z,tail):
            return failure
        rule = (staircase(u,z,tail) or modular(counts,u,z,tail)
                or clocks(counts,u,z,tail) or k_word(counts,u,z,tail)
                or identity(u,z,tail) or reset(counts,u,z,tail))
        if rule and prefix(t):
            return 'yes',rule
