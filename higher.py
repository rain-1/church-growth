"""Structural certificates for lifted iterators. See notes 35–37."""
from arithmetic import I,K,M,D,Z,KM,KKM,R,P,KZ,it,diagonal
import blc
import carrier
import indices
import numerals as nu
from scale import Unknown

RIGHT = diagonal((0,(0,1)))
DOUBLE = diagonal(((0,1),1))
LEFT = diagonal((1,(0,1)))
TRAIL = diagonal(((1,0),1))
WIDTH = ((1,((0,1),)),)
APP = ((0,I),)
SELF = (((0,1),0),)
OMEGA = D,D


def shapes(step):
    a = it(step,M)
    return (it(a,M),(it(step,P),M),((a,M),M),(it(step,M,P),M))


def family(f):
    """Rules apply on n >= 2 unless a single failure is specified."""
    if f==(D,((0,((1,(1,(1,))),)),)):
        return 'no','absorber',0
    if f==(D,((((1,0),((0,1),0)),),)):
        return 'no','one-loop',1
    if len(f)!=1:
        return
    t = f[0]
    if t in (it(APP,it(K,M)),it(((0,(1,)),),it(K,M))):
        return 'yes','peel',2
    if t in (it(((0,it(K,I,a)),),M) for a in [0,1]):
        return 'yes','wrap-zero',2
    if t==(it(R,KM),KZ):
        return 'yes','reverse',2
    if t==((it(R,1,1),Z),):
        return 'yes','reverse',2
    if t in (((it(R,M),Z),M), (D,it(R,KM)), (it(R,KM),D),
             (it(R,KZ),KM),(it(R,D),KM),(it(diagonal((0,(2,))),KM),KM),
             (it(R,I,P),KM),((it(R,I),KM),M)):
        return 'yes','reverse',2
    if t in ((it(diagonal(body),KM),I) for body in ((0,(1,0)),((0,1),0))):
        return 'yes','fixed-I',2
    if t==(it(diagonal(((0,1),I)),KM),M):
        return 'yes','fixed-pair',2
    if t==((it(APP,KKM),M),M):
        return 'yes','peel',2
    if t==(it(D,SELF),M):
        return 'yes','self-powers',2
    if t in (it((M,it(R,M)),M),shapes(RIGHT)[0],
             it((it(R,M),M),M),((it(R,M),P),M),shapes(RIGHT)[2]):
        return 'no','odd-powers',3
    if t in shapes(WIDTH):
        return 'no','odd-list',3
    if t in shapes(DOUBLE) or t==(it(DOUBLE,KM),M):
        return 'yes','even-list',2
    if t in shapes(LEFT):
        return 'yes','left-stack',2
    if t in shapes(TRAIL):
        j = shapes(TRAIL).index(t)
        return [('no','trail',2),('no','trail',2),('no','trail',5),("no","trail",2)][j]
    if t in ((it((((0,a),(1,)),),M,P),M) for a in [0,1]):
        return 'no','three-shells',5
    if t==(it(((0,((2,),)),),I,(M,M)),M):
        # n n and n-fold iteration of n copies are different clocks.
        return 'no','three-shells',5
    if t==(it((M,((0,((2,),)),)),I),M):
        return 'yes','square-shells',2
    if t in ((it(step,x),M) for step,x in [
            (((0,((1,1),)),),KM), (((1,(0,(1,))),),KM),
            (((0,((1,2),)),),I), (((0,((1,2),)),),KM),
            (((0,((2,1),)),),KM), (diagonal(((1,1),2)),I)]):
        return 'yes','shells',2


def contract(f,limit=50):
    """Only contract closed redexes. Erase a discarded operand before visiting it."""
    from positive import free
    def step(t):
        if type(t)==int:
            return t
        if len(t)==2 and type(t[0])==tuple and len(t[0])==1 and not free(t[1]):
            return blc.subst(t[0][0],t[1])
        return tuple(step(v) for v in t)
    for _ in range(limit):
        if len(blc.encode(f))>500:
            break
        g=step(f)
        if g==f:
            break
        f=g
    return f


def decide(f):
    if nu.concrete(f,0) is True:
        for minimum in (1,2):
            if minimum==2 and nu.concrete(f,1) is not True:
                break
            try:
                indices.extract(f,minimum)
                return 'yes','index',minimum
            except (Unknown,RecursionError):
                pass
        if nu.concrete(f,1) is True:
            p = carrier.prove(f)
            if p:
                return p[0],'carrier',p[1]
    proof = family(f)
    if proof:
        if proof[0]=='yes':
            assert all(nu.concrete(f,j) is True for j in (0,1))
        return proof
    # Some closed inputs hide a simple reduct behind discarded arguments.
    g=contract(f)
    if g!=f:
        if g==I:
            return 'yes','erase',0
        if g==OMEGA or g==(OMEGA,):
            return 'no','omega',0
    return 'open','unknown',''
