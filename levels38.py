"""Synthesize a finite application table for unbounded constructor levels."""
from functools import cache
from symbolic import app,lam,free
from proof37 import homogeneous


def descends(body):
    # At level i use X at i-1. If the argument has level j>=i,
    # first solve all calls at j on lower levels. Track a possible j.
    def high(t):
        if t in (0,1,2):return t==0
        if not app(t):raise ValueError
        a,b=map(high,t)
        if b and free(t[0]):raise ValueError
        return b  # only a numeral on the left could preserve j
    try:
        return not high(body)
    except ValueError:
        return False


@cache
def table(body,odd,cut,period):
    """Negative tags are singles, positive tags powers with length >=2
    and parity odd, zero a numeral >=2 of that parity.
    """
    assert descends(body) and cut>=2
    def tag(i):
        return i if i<cut else cut+(i-cut)%period
    levels=range(1,cut+period)
    tags=range(1-cut-period,cut+period)
    rel={(i,j):set() for i in tags for j in tags}
    for j in tags:rel[0,j].add(abs(j))

    def act(a,b):
        return frozenset(z for x in a for y in b for z in rel[x,y])

    def eval_body(t,x,y):
        if type(t)==int:return ({y},{x},{0})[t]
        return act(*(eval_body(v,x,y) for v in t))

    changed=True
    while changed:
        changed=False
        def add(i,j,v):
            nonlocal changed
            if not rel[i,j].issuperset(v):
                rel[i,j].update(v)
                changed=True
        for i in levels:
            for j in tags:
                for p in ({i-1,cut+period-1} if i==cut else {i-1}):
                    add(-i,j,eval_body(body,-p,j))
                # Length 2 or 3 followed by arbitrarily many pairs.
                x={j}
                for _ in range(2+odd):x=act({-i},x)
                add(i,j,x)
                add(i,j,act({-i},act({-i},rel[i,j])))
    return rel


def prove(body,depth,finish):
    if not descends(body):return
    for c,d in [(2,1),(2,2),(3,4),(7,4)]:
        def tag(i):return i if i<c else c+(i-c)%d
        for odd in (0,1):
            rel=table(body,odd,c,d)
            for n in range(2+odd,c+2*d+2,2):
                i=depth(n)
                state={-tag(i)}
                for op in finish:
                    state={z for x in state for z in rel[(x,0) if op=='A' else (0,x)]}
                if state!={0}:break
            else:continue
            break
        else:return c,d


def levels(f):
    if not lam(f):return
    t=f[0]
    finish=''
    while app(t):
        if homogeneous(t[1]):
            if app(t[0]) and homogeneous(t[0][0]):
                count,op=t[0]
                scale=1
                while app(op) and homogeneous(op[0]):
                    scale+=1
                    op=op[1]
                if lam(op) and lam(op[0]) and finish:
                    # For a general tree all large levels must pass.
                    if count!=0 or scale>2:
                        body=op[0][0]
                        if not descends(body):return
                        for odd in (0,1):
                            rel=table(body,odd,2,1)
                            state={-2}
                            for a in finish:
                                state={z for x in state for z in rel[(x,0) if a=='A' else (0,x)]}
                            if state!={0}:return
                        return 2,1
                    return prove(op[0][0],lambda n:n**scale,finish)
            t=t[0]
            finish='A'+finish
        elif homogeneous(t[0]):
            t=t[1]
            finish='P'+finish
        else:return
