"""Lazy reduction with a partially specified previous iterate. See note 248."""
from arithmetic import I, Z
from correlated42 import prefix
from levels41 import factor
from symbolic import app, free, lam, replace, small
from tier35 import simplify

# Atomic closed holes. Each occurrence may be instantiated independently.
N = ('n','index',None)  # arbitrary Church numeral >= 2
A = ('n','prior',None)  # prior map satisfying every listed column
FRESH = ('n','fresh',None)
ONE = (((1,0),),)
EXPAND = (((((2,1),0),),),)
PROBES = (ONE,N,I,Z,(N,),EXPAND,(N,EXPAND))
NUMBERS = (N,ONE,Z)


class Outside(Exception):
    pass


class Machine:
    def __init__(self, columns=None, limit=400):
        self.columns = columns or {}
        self.fuel = limit
        self.memo = {}

    def run(self,t):
        self.fuel -= 1
        if self.fuel < 0 or not small(t,600):
            raise Outside
        if t not in self.memo:
            self.memo[t] = self.reduce(t)
        return self.memo[t]

    def reduce(self,t):
        if not app(t):
            return t
        f = self.run(t[0])
        x = t[1]
        if f == ONE:
            y = self.run(x)
            if lam(y) or y==N or (y==A and self.columns) or (app(y) and y[0]==N):
                return y
        if f == EXPAND:
            y = self.run(x)
            if y==N or (lam(y) and lam(y[0])):
                return y
        if lam(f):
            return self.run(replace(f[0],x))
        if f == A:
            y = self.run(x)
            if y not in self.columns:
                raise Outside
            return self.columns[y]
        if f == N:
            y = self.run(x)
            if y in (N,I,ONE) or (lam(y) and not free(y[0])):
                return y
            # A suspended power, including powers of powers.
            return (N,y)
        if app(f) and f[0]==N:
            g = f[1]
            y = self.run((g,x))
            z = self.run((g,y))
            # The second application is mandatory. Accept any number
            # thereafter only with an invariant class of expressions.
            if y == z or self.run((g,z)) == z:
                return z
            raise Outside
        raise Outside

    def result(self,t):
        y = self.run(t)
        if y in NUMBERS:
            return y
        if lam(y) and self.run(replace(y[0],FRESH)) == I:
            return Z
        raise Outside


def columns(t,prior):
    state = {}
    for arg in PROBES:
        try:
            v = Machine(prior).run((t,arg))
            if v in PROBES:
                state[arg] = v
        except (Outside,RecursionError):
            pass
    return state


def spine(t):
    if part:=factor(t):
        yield part,A
    if app(t):
        for part,root in spine(t[0]):
            yield part,(root,replace(t[1],N))


def invariant(part,root):
    _,body,seed = part
    seed = replace(seed,N)
    nxt = replace(replace(body,A),N)
    state = columns(seed,{})
    seen = set()
    for i in range(16):
        if not state:
            return False
        key = tuple(state.items())
        if i >= 2:
            if key in seen:
                return True
            seen.add(key)
            Machine(state).result(root)
        state = columns(nxt,state)
    return False


def expose(t):
    """Unwind a closed self-application until the input becomes the head."""
    t = (t,0)
    args = []
    for _ in range(120):
        if not small(t,1200):
            raise Outside
        if app(t):
            args.append(t[1])
            t = t[0]
        elif lam(t) and args:
            t = replace(t[0],args.pop())
        else:
            return t,list(reversed(args))
    raise Outside


def wrapped(t):
    h,args = expose(t)
    if h!=0 or len(args)!=3 or args[1]!=I or not lam(args[0]):
        return False
    g,_,probe = args
    if free(g):  # Require input-independent, exact constructor syntax.
        return False
    # Guess the constructor S carried by the first constant in G a.
    body = g[0]
    while app(body) and app(body[0]):
        body = body[0]
    if not app(body) or not lam(body[1]) or free(body[1][0]):
        return False
    def S(x):
        return replace(replace(body[1][0],I),x)
    machine = Machine({I:I})
    return (machine.run((g,I)) == S(I)
            and machine.run((g,S(A))) == S(S(A))
            and machine.run((S(A),I)) == I
            and machine.result((S(A),replace(probe,N))) in NUMBERS)


def prove(t):
    try:
        v = Machine().result((t,N))
        if prefix(t):
            return 'yes','lazy-zero' if v==Z else 'lazy-power'
    except (Outside,RecursionError):
        pass
    try:
        if wrapped(t) and prefix(t):
            return 'yes','wrapper-induction'
    except (Outside,RecursionError):
        pass
    f = simplify(t)
    if lam(f):
        for part,root in spine(f[0]):
            try:
                if invariant(part,root) and prefix(t):
                    return 'yes','probe-induction'
            except (Outside,RecursionError):
                continue
