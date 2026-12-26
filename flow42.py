"""Symbolic call spines with a deferred argument and constant stacks. Note 233."""
from collections import Counter
from functools import cache

from positive42 import prefix
from symbolic import app, lam, I, K, free, replace
from tier35 import simplify


class Outside(Exception):
    pass


def require(q):
    if not q: raise Outside


def atom(c):
    return 'n', c


# Factors 1 and 2 denote n and n^n. None records an
# unknown positive clock >=n, for which equality is never assumed.
N=atom((1,))
BIG=atom(None)
ID=('id',)
SINGLE=()
PUSH=('push',)
ONE=('one',)
R=((0, 1),)


def times(a, b):
    if a is None or b is None: return
    require(len(a)+len(b)<=24)
    return tuple(sorted(a+b))


def above(a, b):
    # product(a) >= product(b)
    if a is None:
        return b in ((), (1,))
    return b is not None and (len(a)>=len(b) and all(x>=y for x, y in zip(reversed(a), reversed(b))))


def divides(k, m):
    return k is not None and m is not None and Counter(k)<=Counter(m)


def push(x, k=SINGLE):
    return ('k', x, k)


def spine(t):
    args=[]
    while app(t):
        t, u=t
        args.append(u)
    return t, tuple(reversed(args))


def delayed(f, k):
    if f==ID: return f
    if f[0]=='k': return f
    if f[0]=='pow': return 'pow', f[1], times(f[2], k)
    return 'pow', f, k


def dominated(t, base, env):
    """Stack depth <= argument depth, over a common bottom type."""
    if t==0: return True
    if type(t)==int:
        return t>=2 and env[t-2] and env[t-2][0]==base
    if t==I: return base=='id'
    return app(t) and all(dominated(u, base, env) for u in t)


def steps(f, base):
    if f[0]!='lambda' or not lam(f[1]): return 0
    h, args=spine(f[1][0])
    if h!=1 or not args or args[0]!=(1,): return 0
    if all(dominated(v, base, f[2]) for v in args[1:]): return len(args)-1
    return 0


def bottom(base):
    return BIG if base=='n' else ID


def preserves(a, base):
    """Does a take stacks of height j to stacks of height at most j?"""
    if a[0]==base or a==ID: return True
    if a[0]=='k' and a[1][0]==base and a[2]==SINGLE: return True
    if a[0]=='pow':
        return a[1][0]=='lambda' and a[1][1]==(0, 0)
    if a[0]!='transport': return False
    _, op, k, v=a
    if not steps(op, base): return False
    if v[0]=='pow' and steps(v[1], base) and above(v[2], k):
        return True
    return preserves(v, base)


def machine(t, fixed=False, log=None):
    """Symbolic application at n>=2, or n=3 when fixed. Failure raises Outside."""
    budget=3000
    def note(s):
        if log is not None:log.add(s)
    def tick():
        nonlocal budget
        budget-=1
        require(budget>=0)

    def visit(t, e):
        tick()
        if type(t)==int:
            return e[t]
        if app(t): return call(visit(t[0], e), visit(t[1], e))
        if t==I: return ID
        if t==K: return PUSH
        if t==(((1, 0),),): return ONE
        if not free(t[0]): return push(visit(t[0], (None,)+e))
        if app(t[0]) and t[0][1]==0 and not free(t[0][0]):
            return visit(t[0][0], (None,)+e)
        return 'lambda', t[0], tuple(v if free(t[0], j+1) else None for j, v in enumerate(e))

    def apply_seq(x, args):
        for a in args: x=call(x, a)
        return x

    @cache
    def call(x, y):
        tick()
        if x==ONE: return y
        if x==ID: return y
        if x==PUSH: return push(y)
        if x[0]=='k':
            require(x[2]==SINGLE)
            return x[1]
        if x[0]=='bounded' and x[1]==SINGLE and y[0]=='n':
            return BIG
        if x[0]=='n':
            if y==ONE: return ONE
            if y[0]=='n':
                if x==y==N: return atom((2,))
                return BIG
            return delayed(y, x[1])
        if x[0]=='lambda': return visit(x[1], (y,)+x[2])
        if x[0]=='pow':
            if (x==y and x[2] is not None and x[1][0]=='lambda'
                    and x[1][1]==((1, ((0, 1),)),)):
                return ONE
            if fixed and x[2] is not None and len(x[2])<=3:
                # The two exact clock factors are n and n^n at input 3.
                count=3**sum(1 if i==1 else 3 for i in x[2])
                require(count<=128)
                for _ in range(count):
                    y=call(x[1], y)
                return y
            return loop(x[1], x[2], y)
        if x[0]=='transport':
            # H a b = a (g b) (W b). Defer moving g through k layers until
            # the final b is known and the dependencies of W can be checked.
            _, op, k, a=x
            body=op[1][0]
            r, args=spine(body)
            require(r==1 and bool(args))
            require(not any(free(u, 1) for u in args))
            if y[0] in ('n', 'id') and steps(op, y[0]):
                note('staircase')
                if preserves(x, y[0]):
                    return bottom(y[0])
                if a==push(push(ID)) and len(args)>=3 and args[1]==args[2]==0:
                    return bottom(y[0])
                if y==ID and a[0]=='n':
                    return ID
            d=args[0]==(1,)
            require(d or args[0]==0)
            if d:
                require(not any(free(u) for u in args[1:]))
            v=call(a, push(y, k) if d else y)
            tail=tuple(visit(u, (y, None)+op[2]) for u in args[1:])
            if not tail: return v
            return loop(('append', tail), k, v)
        if x[0]=='append': return apply_seq(y, x[1])
        if x[0]=='hide':
            v=call(x[1], y)
            require(v[0]=='k')
            return v
        if x[0]=='stage':
            _, f, k, z=x
            if k is not None and y[0]=='lambda' and y[1]==(0, I):
                body=f[1][0]
                if body==((2, 0), 1) and f[2][0]==atom(k):
                    return call(z, ID)
        raise Outside

    def peels(f):
        if f[0]=='append': return len(f[1])
        if f[0]=='lambda':
            head, args=spine(f[1])
            if head==0: return len(args)
        return 0

    def clock(t, env):
        if free(t): return
        z=visit(t, (None,)+env)
        if z[0]=='n': return z[1]

    def cycle(op, k):
        """One of two opposite ways of going once around a clock."""
        body, env=op[1:]
        h, args=spine(body)
        if len(args)!=3: return
        g, w, v=args
        if g==(((2, 1),),):
            if divides(clock(h, env), k) and visit(w, (BIG,)+env)[0]=='n':
                return True
        if (g==((0, 0),) and w==((2,),) and v==(1,)
                and divides(clock(h, env), k)):
            return True

    def rise(f, x):
        """A tower of constant wrappers generated at the identity probe."""
        if f[0]!='lambda' or not lam(f[1]): return
        b=f[1][0]
        if not (app(b) and b[0]==0): return
        while app(b) and b[0]==0: b=b[1]
        if b==((2, I),) and call(x, ID)==ID: return True

    def shrink(f, k, x):
        """Under a constant, an application removes a copy of R, D or K."""
        body=f[1]
        if app(body) and lam(body[1]) and not free(body[1][0]):
            if clock(body[0], f[2]): body=body[1]
        if not (lam(body) and not free(body[0])): return
        v=replace(body[0], I)
        a, args=spine(v)
        if a==0 and len(args)>=3 and args[0]==(R,) and all(u==I for u in args[1:]):
            return above(k, x[1])
        if k is None or k!=x[1] or not lam(v): return
        return v[0] in (((1, ((0, 0),)), (1,)), (((1, K), 0), 0))

    @cache
    def loop(f, k, x):
        tick()
        if f==PUSH: return push(x, k)
        if x[0]=='n':
            if f[0]=='lambda' and shrink(f, k, x):
                note('shrinking-function')
                return push(ID)
            if f[0]=='lambda' and cycle(f, k):
                note('cyclic-stack')
                return BIG
            if f[0]=='probe' and k is not None and f[1]==k:
                note('identity-probe')
                return push(ID)
        if rise(f, x):
            return 'probe', k
        if f[0]=='lambda' and lam(f[1]):
            b=f[1][0]
            if b==((2, 0), 1) and f[2][0]==atom(k) and k is not None:
                note('identity-probe')
                return 'stage', f, k, x
            if lam(b) and app(b[0]) and b[0][0]==(2, 1) and not free(b[0][1], 2):
                return 'hide', x
        if f[0]=='lambda' and lam(f[1]) and spine(f[1][0])[0]==1:
            return 'transport', f, k, x
        if f[0]=='lambda' and f[1]==((0, K), 0) and x[0]=='n':
            note('stack-envelope')
            return 'bounded', x[1]
        if x[0]=='bounded' and above(k, x[1]) and peels(f)==1 and call(f, BIG)[0]=='n':
            return BIG
        if x[0]=='k' and x[2]!=SINGLE and peels(f):
            v=x[1]
            if k is not None and k==x[2] and peels(f)==1: return v
            if peels(f)==1 and above(k, x[2]) and v[0]=='n' and call(f, BIG)[0]=='n':
                return BIG
        # A long orbit may enter a type invariant after one or two steps.
        for i in range(2):
            z=call(f, x)
            if i==0 and peels(f)==1:
                if z[0]=='k' and z[2]==k and k is not None:
                    return push(z[1])
                if z[0]=='bounded' and above(k, z[1]) and call(f, BIG)[0]=='n':
                    return 'bounded', SINGLE
            if z==x: return x
            if z[0]=='n' and call(f, BIG)[0]=='n': return BIG
            x=z
        if call(f, x)==x: return x
        raise Outside
    try:
        return call(visit(t, ()), N)
    finally:
        call.cache_clear()
        loop.cache_clear()


def prove(t):
    """Try the universal proof before checking for an obstruction at three."""
    for f in dict.fromkeys((simplify(t), t)):
        try:
            notes=set()
            v=machine(f, log=notes)
            if (v[0]=='n' or v in (push(ID), ONE)) and prefix(t, 2):
                return 'yes', '+'.join(sorted(notes)) or 'deferred-spine'
        except (Outside, RecursionError): pass
    try:
        v=machine(simplify(t), True)
        if v==ID or (v[0]=='k' and (v[1][0] in ('n', 'k') or v[2]!=SINGLE)):
            return 'no', 'third-binder', 3
    except (Outside, RecursionError): pass
