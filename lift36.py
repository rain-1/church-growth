"""Positive index interpretation with delayed entry and cyclic powers, n >= 8."""
from itertools import count
from arithmetic import I
from symbolic import app, free
from indices import render, power, times, iteration
from scale import Unknown


def floor(k):
    if type(k)==int:
        return min(k,8)
    if type(k)==str or k[0] in ('v','iter'):
        return 8
    op,a,b=k
    x,y=floor(a),floor(b)
    if op=='-':
        return max(0,x-b)
    return min(8,x*y if op=='*' else x**y)


def parity(k,n):
    if type(k)==int:
        return k%2
    if k=='n':
        if n is None:
            raise Unknown
        return n
    if k[0] in ('v','iter'):
        raise Unknown
    op,a,b=k
    if op=='^' and floor(b):
        return parity(a,n)
    if op=='-':
        return (parity(a,n)-b)%2
    if op=='*':
        return parity(a,n)*parity(b,n)
    raise Unknown


def extract(f,n=None,*,sandwich=False):
    serial=count()
    fuel=6000
    identity=('I',)
    zero=('K',identity)

    def number(x):
        if floor(x)<8:
            raise Unknown
        return 'N',x

    def run(t,env):
        if type(t)==int:
            return env[t]
        if t==I:
            return identity
        if app(t):
            return act(run(t[0],env),run(t[1],env))
        if not free(t[0]):
            return 'K',run(t[0],(None,)+env)
        return 'L',t[0],env

    def compose(k,g):
        if g[0] in ('K','I'):
            return g
        if g[0]=='N':
            return number(power(g[1],k))
        if g[0]=='P':
            return compose(times(g[1],k),g[2])
        return 'P',k,g

    def repeat(k,g,x):
        history=[]
        for j in range(min(6,floor(k))):
            if j>=2 and x==history[-2]:
                return history[-2+(parity(k,n)-j)%2]
            history.append(x)
            steps=k if not j else ('-',k,j)
            # Permit a fixed stack of unused arguments on the carrier.
            depth=0
            base=x
            while base[0]=='K':
                depth+=1
                base=base[1]
            if base[0]=='N':
                def wrap(u):
                    for _ in range(depth):
                        u=('K',u)
                    return u
                v=('v',next(serial))
                try:
                    z=act(g,wrap(number(v)))
                    for _ in range(depth):
                        if z[0]!='K':
                            raise Unknown
                        z=z[1]
                    if z[0]=='N':
                        return wrap(number(iteration(steps,base[1],v,z[1])))
                except Unknown:
                    pass
            try:
                z=act(g,x)
            except Unknown:
                break
            if z==x:
                return x
            x=z
        return 'U',k,g,history[0]

    def transport(k,g,seed,arg):
        # h'(x)=u(h(v(x))). Under iteration the two transforms move
        # independently. A fresh probe cannot inspect the old function.
        from indices import contains
        x,h=('v',next(serial)),('v',next(serial))
        calls=[]
        op=('probe',next(serial),calls,h)
        step=act(act(g,op),number(x))
        if step[0]!='N' or contains(x,step[1]) or not calls:
            raise Unknown
        v=calls[0]
        # An inner loop may have called h on its own moving variable.
        # Reject such a call even if it had only one syntactic occurrence.
        def local(a,allowed):
            if type(a)!=tuple:return True
            if a[0]=='v':return a in allowed
            if a[0]=='iter':
                _,count,start,binder,body=a
                return local(count,allowed) and local(start,allowed) and local(body,allowed|{binder})
            return all(local(t,allowed) for t in a[1:])
        if not local(v,{x}) or not local(step[1],{h}) or not all(a==v for a in calls):
            raise Unknown
        entry=number(iteration(k,arg[1],x,v))
        state=act(seed,entry)
        if state[0]!='N':raise Unknown
        return number(iteration(k,state[1],h,step[1]))

    def observe(k,g,seed,arg):
        if sandwich and arg[0]=='N':
            try:return transport(k,g,seed,arg)
            except Unknown:pass
        # Observe an entire function orbit at one probe. The step can
        # inspect its predecessor *only* by applying it to this probe.
        start=act(seed,arg)
        if start[0]=='N':
            v=('v',next(serial))
            try:
                step=act(act(g,('H',next(serial),arg,number(v))),arg)
                if step[0]=='N':
                    return number(iteration(k,start[1],v,step[1]))
            except Unknown:
                pass
        step=act(act(g,('H',next(serial),arg,start)),arg)
        if step==start:
            return start
        raise Unknown

    def act(g,x):
        nonlocal fuel
        fuel-=1
        if fuel<0:
            raise Unknown
        if g==identity:
            return x
        if g[0]=='N':
            return compose(g[1],x)
        if g[0]=='K':
            return g[1]
        if g[0]=='probe':
            if x[0]!='N':raise Unknown
            g[2].append(x[1])
            return number(g[3])
        if g[0]=='H':
            if x==g[2]:
                return g[3]
            raise Unknown
        if g[0]=='U':
            return observe(*g[1:],x)
        if g[0]=='P':
            return repeat(g[1],g[2],x)
        return run(g[1],(x,)+g[2])

    try:
        y=act(run(f,()),number('n'))
        if y==zero:
            return '0'
        if y[0]=='N':
            return render(y[1])
    except (Unknown,RecursionError):
        pass


# Direct consequences of the inductions in notes 51–53. These are separate
# from automatic extraction and tied to the case ledger by its digest.
def lemma(case):
    if case in ('G178','G247'):
        return 'n'
    if not case.startswith('C'):
        return
    j=int(case[1:])
    if j in (3,8,10,13):
        return '0'
    if j in (1,9,14,15,16,19,22,26,31,32,33,37,45,54,55,56):
        return 'n'
    if j in (17,65):
        return '(n^n)'
    if j in (4,6):
        return '(n^((n^(n*n))*(n^(n*n))))'
    if j in (20,44):
        return 'iter(((n*n)-n), n, x0 -> (n^x0))'
    if j==28:
        return '(n^(n^(n-1)))'
    if j==50:
        return '(n^(iter((n-1), n, x0 -> (x0^x0))^n))'
    if j==51:
        return 'n ; (n^n)'
    if j==62:
        return '(n^(n^n)) ; n'
    if j==64:
        return '(n^n) ; n'


def branches(g,j):
    if k:=extract(g):
        return (k,),'induction'
    a,b=(extract(g,n) for n in (0,1))
    if a and b:
        return ((a,) if a==b else (a,b)),'cycle'
    if k:=lemma(j):
        return tuple(k.split(' ; ')),'lemma'
    return (),None
