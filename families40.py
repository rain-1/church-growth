"""Inductive tail tests for unbounded nesting, see note 85."""
from arithmetic import M,KM,I,D,K,R,diagonal,it
from proof37 import homogeneous
from symbolic import app,lam
import depth36
import higher

ONE=diagonal((1,0))
APPEND=((0,1),)
WORDS=(diagonal((1,(2,0))),diagonal((2,(1,0))))


def factors(x):
    # Count nested numerical iterators, leaving the base operator.
    args=[]
    while app(x) and homogeneous(x[0]):
        args.append(x[0])
        x=x[1]
    return args,x


def words(t):
    # N for numbers, T for words containing a translation.
    if homogeneous(t):return 'N'
    if t in WORDS:return 'T'
    if not app(t):return
    f,x=t
    ks,base=factors(f)
    if ks and base==D:return words(x)
    a=words(f)
    if a:
        if x==I and a=='T':return 'N'
        return words(x)


def ranked(t):
    # '+' implies numerical. '?' is still a rank block.
    if homogeneous(t):return '+'
    if t in (I,ONE,KM,(M,I),(M,KM)):return '?'
    if not app(t):return
    x,y=t
    ks,op=factors(x)
    if ks:
        if lam(op) and lam(op[0]) and depth36.constructor(op[0][0]):
            if ranked(y):return '?'
        if lam(op) and app(op[0]) and op[0][0]==0 and lam(op[0][1]):
            if depth36.constructor(op[0][1][0]) and ranked(y):return '?'
    if ranked(x) and ranked(y):
        return ranked(y)


def peel(t):
    if not app(t):return False
    a,b=t
    clocks,step=factors(a)
    if clocks and b==it(K,M) and step in (APPEND,D):
        return True
    if clocks and step==APPEND and b==it(R,M):
        return True
    if clocks and step==D and app(b) and b[1]==M:
        qs,op=factors(b[0])
        if qs and op in (higher.LEFT,higher.DOUBLE):return True
    return False


def memory(t):
    if not app(t):return
    x,y=t
    ks,op=factors(x)
    if ks and op in (higher.LEFT,higher.DOUBLE) and (homogeneous(y) or y==KM):
        return 'map'
    if homogeneous(t):return 'num'
    if memory(x)=='map' and (x==y or memory(y)=='num' or y==I):
        return 'num'
    if memory(x)==memory(y)=='num':return 'num'


def decide(g):
    if not lam(g):return
    t=g[0]
    if peel(t):return 'long-clock'
    if words(t)=='N':return 'word-I'
    if ranked(t)=='+':return 'ranks'
    if memory(t)=='num':return 'pair-I'
