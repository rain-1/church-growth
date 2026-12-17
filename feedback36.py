"""Feedback with an input-dependent clock. See report 57."""
from dataclasses import dataclass, replace
import finish34
import races
import restart
import towers as t

X,Y,N='x0','x1','n'
SQUARE=('*',X,X)
LINEAR=(X,('*',2,X))
QUADRATIC=(SQUARE,('*',X,N),('*',N,X))


def normalize(e):
    if type(e)!=tuple:
        return e
    if e[0]=='iter':
        _,k,s,x,g=e
        return 'iter',normalize(k),normalize(s),x,normalize(g)
    op,a,b=e
    a,b=normalize(a),normalize(b)
    if op=='^' and type(a)==tuple and a[0]=='^':
        return normalize(('^',a[1],('*',a[2],b)))
    if op=='*' and str(a)>str(b):
        a,b=b,a
    return op,a,b


def reference(j,br):
    if j in (2065,2066,2067,2068,2070,2071,2088):
        base={2065:N,2066:X,2067:N,2068:X}.get(j,Y)
        seed=N if j in (2065,2066,2070) else X
        count=X if j==2088 else ('-',X,1)
        return 'iter',N,N,X,('iter',count,seed,Y,('^',base,Y))
    return finish34.parse(br[j][3:-5])


@dataclass(frozen=True)
class Race:
    tree: tuple
    first: t.Orbit
    band: int
    clock: int
    offset: int

    def probe(self):
        return races.prefix(self.tree,7+self.offset)[0]


def compile_race(e):
    if not (type(e)==tuple and e[:4]==('iter',N,N,X)):
        return
    h,=set(t.loops(e[4]))
    _,k,s,y,g=h
    # Expand two consecutive applications of the same frozen power.
    # Include an update in the seed or an earlier loop with the same base.
    if y==Y and k==('-',X,1) and h==e[4]:
        for b in (N,X):
            step=('^',b,Y)
            if g==('^',b,step) and s==('^',b,b):
                return compile_race((*e[:4],('iter',('-',('*',2,X),1),b,Y,step)))
            if g==step and s==('iter',X,b,Y,step):
                return compile_race((*e[:4],('iter',('-',('*',2,X),1),b,Y,step)))
    if y!=Y or any(t.loops(s)) or any(t.loops(g)):
        return
    offset=0
    if type(k)==tuple and k[0]=='-':
        _,k,offset=k
        if offset not in (1,2,3):
            return
    if k not in LINEAR+QUADRATIC:
        return
    # Bounded product/power trees, with y always present in an exponent.
    def size(v):
        if v in (X,N,Y):
            return 1
        if v[0] in ('*','^'):
            return size(v[1])+size(v[2])
        raise ValueError
    finish=t.rewrite(e[4],h,Y)
    if max(map(size,[s,g,finish]))>5 or Y not in str(finish):
        return
    first=races.initial(e)
    t.check(first)
    return Race(e,first,int(k in QUADRATIC),t.compound(t.rewrite(k,X,'x'),t.STATE),-offset)


def guess(a,b):
    return (a.band-b.band or t.compare(a.first.speed,b.first.speed)
            or t.compare(t.probe(a.first,6),t.probe(b.first,6))
            or t.compare(a.clock,b.clock) or t.compare(a.probe(),b.probe()))


def compare(a,b,relation):
    if a.band!=b.band:
        return a.band-b.band,'linear vs quadratic'
    left,right=a.tree,b.tree
    if normalize(restart.shift(left))==normalize(restart.shift(right)):
        return 0,'normalized step'
    d,why=relation(a.first,b.first)
    if d is None:
        return None,why
    if d:
        if a.band and a.clock!=b.clock:
            small,big=(a,b) if d<0 else (b,a)
            if t.compare(big.clock,small.clock)<0:
                f=small.first
                raised=replace(f,finish=('^',f.finish,4))
                if relation(raised,big.first)[0]!=-1:
                    return None,'insufficient margin'
                return d,'fourth power'
        return d,'first '+why
    if a.clock!=b.clock:
        if not a.band:
            return None,'different linear clocks'
        return t.compare(a.clock,b.clock),'second clock'
    d=restart.decoration(left,right)
    if d is not None:
        return (d>0)-(d<0),'decoration'
    # Equal clock apart from a bounded offset. Align the remaining steps.
    if t.height(a.first.step)==t.height(b.first.step):
        def prefix(r):
            _,w,h=races.prefix(r.tree,7+r.offset)
            return w,h
        u,h=prefix(a)
        v,j=prefix(b)
        D=t.power(t.STATE,t.const(12))
        def beats(x,y,i,j):
            return t.compare(t.tower(max(i-j,0),x),
                             t.power(t.tower(max(j-i,0),t.power(y,D)),D))>0
        if beats(u,v,h,j):
            return 1,'second reserve'
        if beats(v,u,j,h):
            return -1,'second reserve'
    return None,'unproved'


def models(br,candidates):
    pool={j:compile_race(reference(j,br)) for j in range(2064,2163)}
    assert all(pool.values())
    for k in candidates:
        if 'x1' in k:
            try:
                if race:=compile_race(finish34.parse(k)):
                    pool[k]=race
            except (ValueError,AssertionError):
                pass
    return pool
