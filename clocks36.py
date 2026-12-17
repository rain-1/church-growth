"""Clock intervals and monotone decorations in the feedback family (note 58)."""
import re
import finish34
from feedback36 import normalize


def clock_rows():
    # Each tuple describes the inner clock, seed, update and decoration.
    # Rounds, number of steps, seed, step, final power.
    f='y^y'
    a='y^(y*y)'
    b='y^(y^y)'
    q='n*n'
    p='n^n'
    def row(clock='x',seed='x',step=f,end='@',rounds='n'):
        inner=f'iter({clock},{seed},x1 -> {step})'
        k=f'iter({rounds},n,x0 -> {end.replace("@",inner)})'
        return normalize(finish34.parse(re.sub(r'\b[xy]\b',lambda m:'x0' if m[0]=='x' else 'x1',k)))
    yield 2063,[row('x-3','n','n^y')]
    yield 2075,[row('x-1','n','n^y','x^@')]
    yield 2077,[row('x-1','x','x^y','n^@')]
    def tail(k):
        return [row(end='@^x',rounds=k),row(step=a,rounds=k),
                row(end='x^@',rounds=k),row(seed='x^x',rounds=k),
                row(step=b,rounds=k),row('x*x',rounds=k)]
    yield 2162,[row('x*x',end='@^x'),row('x*x',step=a),
                row('x*x',end='x^@'),row('x*x','x^x'),row('x*x',step=b),
                row('x*(x*x)'),row('x^n-1','x','x^y'),row('x^n-1'),
                row('n^x-1','x','x^y'),row('x^n','n','n^y')]
    yield 2165,[row('x^x-1','n','n^y')]
    yield 2166,[row('n^x-1'),row('x^x-1','n')]
    yield 2169,[row('n^x','n','n^y')]
    yield 2180,[row('x^x',end='@^x'),row('x^x',step=a),
                row('x^x',end='x^@'),row('x^x','x^x')]
    seed=normalize(finish34.parse('iter(n,n^(n^n),x0 -> iter(x0,x0,x1 -> x1^x1))'))
    yield 2181,[row('x^x',step=b),row('x*(x^x)'),row('x^(x*x)'),seed,row('x^(x^x)')]
    yield 2183,[row('x-1','n','n^y',rounds=q)]
    yield 2184,[row('x-1','n',rounds=q)]
    yield 2191,tail(q)+[row('x^x',rounds=q),row(rounds='n*(n*n)')]
    yield 2195,[row(step='n^y',rounds='(n^n)-1')]
    yield 2201,[row(step=a,rounds=p)]+tail(p)[4:]+[row(rounds='n*(n^n)'),row(rounds='n^(n*n)'),row(rounds='n^(n^n)')]


def install(p,scale):
    todo={}
    for group in p.keys.values():
        for k in group:
            if k not in p.rank and 'x1' in k:
                todo.setdefault(normalize(finish34.parse(k)),[]).append(k)
    for j,k in [(2078,'iter(n,n,x0 -> x0^iter(x0-1,x0,x1 -> x0^x1))'),
                (2184,'iter(n*n,n,x0 -> iter(x0-1,x0,x1 -> x0^x1))')]:
        for x in todo.pop(normalize(finish34.parse(k)),[]):
            p.rank[x]=j*scale
            p.method[x]='clock alias'
            p.edges.append((x,'=',j,'absorb last step'))
    for j,rows in clock_rows():
        assert not p.slots[j]
        low=j*scale
        for e in rows:
            if e not in todo:
                continue
            ks=todo.pop(e)
            key=p.add(ks[0],j)
            p.edges.extend([('#'+str(low),'<',ks[0],'clock interval'),
                            (ks[0],'<',j+1,'clock interval')])
            for k in ks:
                p.rank[k]=key
                p.method[k]='clock interval'
                if k!=ks[0]:
                    p.edges.append((k,'=',ks[0],'multiplication'))
            low=key
