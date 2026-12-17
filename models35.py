"""Extract numerical indices for the residual programs. See notes 45–46."""

import hashlib

import blc
import diagonals
import pairs
from arithmetic import I,M,P,it
from symbolic import app,lam


def compile_map(f):
    """Interpret h at one arbitrary level, then read the clock and the consumer."""
    def evaluate(b):
        if type(b)==int:
            return ('x',diagonals.Map('i','u'),'n')[b]
        if not app(b):
            raise ValueError
        return diagonals.apply(*map(evaluate,b))
    if not lam(f):
        return
    b=f[0]
    for node in walk(b):
        if not (lam(node) and lam(node[0])):
            continue
        try:
            formula=evaluate(node[0][0])
        except ValueError:
            continue
        if not isinstance(formula,str):
            continue
        for seed,u in [(M,'n'),(I,'1'),((M,I),'1'),(P,'(n^n)')]:
            for count,k in [(M,'n'),(P,'(n^n)')]:
                h=it(node,seed,count)
                for term,end in [(it(h,M),'@^n(n)'),((h,M),'@(n)'),(((h,M),M),'(n^@(n))')]:
                    if term==b:
                        return formula,end.replace('@',f'h[{k},{u}]')
            if b==(it((M,node),seed),M):
                return formula,f'h[(n*n),{u}](n)'


def walk(t):
    yield t
    if type(t)==tuple:
        for c in t:
            yield from walk(c)


# Formulas outside the one-level map calculus. T(k)=U(n,k,n).
def fixed():
    rows={}
    def put(js,k):
        for j in str(js).split():
            assert int(j) not in rows
            rows[int(j)]=k
    put(1,'n*n')
    put('2 108','n^n ; n')
    put(3,'T(n)')
    put(4,'a(J^n(1))')
    put('5 6 7','0')
    put(8,'n ; 0')
    put(9,'T(iter(n,1,k -> k*T(2*k-1))-1)')
    put(10,'F^(n-1)(n)')
    for j,g in enumerate([
        'F^(x-1)(x)^x','U(x,x-1,x)^x','U(x,2*x-1,x)','F^x(x)',
        'F^(x-1)(x)','U(x,x-1,F(x))','U(x,x-1,x)',
        'iter(x-1,x,y -> (y^y)^y)','F^(x*x-1)(x)','F^(F(x)-1)(x)',
        'iter(x-1,x,y -> (x^y)^y)','iter(x-1,x,y -> x^F(y))',
        'U(x,x*x-1,x)','U(x,F(x)-1,x)','x^F^(x-1)(x)','U(x,x,x)','F(x)'],11):
        put(j,f'iter(n,n,x -> {g})')
    put(28,'F^n(n) ; n')
    put(29,'iter(n*n,n,x -> F^(x-1)(x))')
    put(30,'iter(n*n,n,x -> U(x,x-1,x))')
    put(31,'n^(T(n-2)^(n*n))')
    put('33 34','n^(T(n-2)^n)')
    put(35,'n^(iter(n-2,n,y -> n^(y*y))^n)')
    put(45,'T(n*n)')
    put('32 46','n^(T(n-1)^n)')
    put(47,'T(2*n)')
    put(48,'T(n)')
    put('50 51','T(n-1)')
    put(52,'n^iter(n-2,n,y -> n^(y*y))')
    put(53,'T(P-3)')
    put(58,'n^n ; n')
    put(65,'n^(P^T(n-2))')
    put(66,'n^(n^n)')
    put('49 67','T(n)')
    put('68 95','n')
    put(69,'n ; n^n ; n^n')
    put(70,'n^F^(n-1)(n)')
    put(71,'n')
    put(89,'iter(n,n,x -> F^x(n))')
    put(96,'n ; n^U(H^p(n),H^p(n)-1,H^p(n))')
    put('97 98','n ; n^n')
    put(103,'n^n ; n')
    put(104,'n^P ; n')
    put(105,'n^n ; n')
    put(106,'T(n)')
    put(114,'T(n+1)')
    put(107,'n^(n^iter(n-2,n,y -> n^(y*y)))')
    return rows


HIGH={'h[i,u]^x(n)':'L','(h[i,u]^x(x)^x)':'A',
      'h[i,u]^x((x^x))':'C','(x^h[i,u]^x(x))':'D'}


def models(missing):
    assert hashlib.sha256('\n'.join(map(blc.encode,missing)).encode()).hexdigest()==(
        'c9d8f66fe187126015b0ce81eb3c659fc666fb3527df26f432b9dea4737ef189')
    manual=fixed()
    for j,(f,group) in enumerate(missing.items(),1):
        step=''
        kind='fixed'
        if pair:=pairs.extract(f):
            value=' ; '.join(pair)
            kind='pairs'
        elif rule:=compile_map(f):
            step,value=rule
            kind='map'
            if step in HIGH:
                value=value.replace('h[',HIGH[step]+'[')
                kind='diagonal'
            elif '^' in step.split('h[i,u]')[-1][:1]:
                assert step in ('h[i,u]^x(x)','h[i,u]^(x^x)(x)','h[i,u]^(x*x)(x)') and ',1]' in value,step
                value='n'
            else:
                assert step.count('h[i,u]')==1
        else:
            value=manual.pop(j)
        yield 'M'+str(j),blc.encode(f),group,kind,step,value
    assert not manual,manual
