"""Collapse alternating wrappers and lists into an arithmetic two-step orbit."""
from arithmetic import I, M, P, KM, LIST_M
from families import PUSH
from symbolic import app, lam

STEPS={
    ((0,((1,1),)),):'F',   # a (K (a a))
    ((0,((1,2),)),):'T',   # a (K (a M))
    ((0,((2,1),)),):'power',
    ((1,(0,(1,))),):'late', # M (a (K a))
    PUSH:'H', LIST_M:'E',
}


def clock(t):
    if t==M:
        return 'n'
    if app(t):
        a,b=map(clock,t)
        if a and b:
            return f'({b}^{a})'


def raised(x):
    return 'n^'+(f'({x})' if x.startswith('n^') else x)


def result(kind,half,seed,odd,count,tail):
    """The current state is either a numeral, K numeral or repeated list."""
    if kind in ('H','E'):
        if seed==KM:
            if kind!='E' or tail!=1 or count:
                return
            # First update yields M. The final M completes a remaining list.
            return ('n^' if odd else '')+f'E^{half}(n)'
        if seed not in (M,P):
            return
        if kind=='E' and seed==P and half=='p':
            x='E(q)'
        elif kind=='H' and seed==M and half=='p':
            x='v'
        else:
            x=kind+'^'+half+('(n)' if seed==M else '(P)')
        if odd:
            if kind=='E':
                if count:
                    x=f'E({count}*{x})'
                elif seed==M:
                    x=f'E^({half}+1)(n)'
                else:
                    x=f'E({x})'
            else:
                length=x if not count else x+'*'+count
                x=f'U({x},{length},n)'
            count=None
            tail-=1
        if count:
            x=f'({x}^{count})'
        for _ in range(tail):
            x=raised(x)
        return x

    if seed==I:
        if kind!='T':
            return
        # I -> K M -> M. One fewer pair on the even branch.
        shift=odd-1
        wrapped=odd
    elif seed in (KM,M,P):
        wrapped=(seed==KM)^bool(odd)
        early=kind!='late'
        shift=int(seed==P)+int(odd and (early!=(seed==KM)))
    else:
        return
    if wrapped:
        tail-=1
    elif count:
        if kind in ('late','power') and count=='n':
            shift+=1
        else:
            extra=count
            return raised('('+orbit(kind,half,shift)+'^'+extra+')')
    if kind=='T':
        shift+=tail
        tail=0
    x=orbit(kind,half,shift)
    for _ in range(tail):
        x=raised(x)
    return x


def orbit(kind,half,shift):
    k=half if not shift else f'({half}{shift:+})'
    if kind=='T':
        return f'T{k}' if shift else f'T({k})'
    if kind=='F':
        return f'F^{k}(n)'
    return f'n^(n^{k})'


def extract(f):
    if not lam(f):
        return
    body=f[0]
    length=0
    while app(body) and body[1]==M:
        body=body[0]
        if not app(body):
            return
        # Try every possible split between the seed and appended operands.
        length+=1
        count=None
        inner=body
        if length==1 and clock(body[0]):
            count=clock(body[0])
            inner=body[1]
        if not (app(inner) and app(inner[0])):
            continue
        (k,step),seed=inner
        c=clock(k)
        if not c or step not in STEPS:
            continue
        half={'n':'p','(n^n)':'r'}.get(c,f'floor({c}/2)')
        values=tuple(result(STEPS[step],half,seed,e,count,length) for e in (0,1))
        if all(values):
            return values[:1] if values[0]==values[1] else values
