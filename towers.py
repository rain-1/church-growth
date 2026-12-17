"""Certificates for variable-height exponential iteration. See report 33."""
from collections import Counter
from dataclasses import dataclass
from functools import cache, cmp_to_key
from math import gcd
import csv
import scale
import indices
import blc

# Sparse hereditary base n. Nodes are interned since an iterate may mention
# the previous exponent several times, even after collecting common powers.
nodes = []


@cache
def intern(terms):
    nodes.append(terms)
    return len(nodes)-1


def pack(d):
    return intern(tuple(sorted((e,c) for e,c in d.items() if c)))


def const(c):
    return pack({0:c})


ZERO = const(0)
ONE = const(1)


def exp(x):
    return intern(((x,1),))


N = exp(ONE)


@cache
def plus(a,b):
    d = Counter(dict(nodes[a]))
    d.update(dict(nodes[b]))
    return pack(d)


@cache
def mul(a,b):
    d = Counter()
    for x,c in nodes[a]:
        for y,v in nodes[b]:
            assert x >= 0 and y >= 0  # never multiply the raw logarithm
            d[plus(x,y)] += c*v
    return pack(d)


@cache
def power(a,b):
    (e,c), = nodes[a]
    if c != 1:
        raise ValueError('power requires one n-monomial')
    return exp(mul(e,b))


# -1 in the exponent dictionary stands for the atom log_n z, where
# z dominates every fixed-height term in n. Only nonnegative powers occur.
@cache
def variable(e):
    return e < 0 or any(variable(i) for i,c in nodes[e])


@cache
def outer_variable(e):
    # A second formal logarithm, above all expressions in the first.
    return e==-2 or (e>=0 and any(outer_variable(i) for i,c in nodes[e]))


@cache
def compare(a,b):
    if a == b:
        return 0
    if a == -2:
        return -1 if outer_variable(b) else 1
    if b == -2:
        return -compare(b,a)
    if a == -1:
        return -1 if variable(b) else 1
    if b == -1:
        return -compare(b,a)
    d = dict(nodes[a])
    for e,c in nodes[b]:
        d[e] = d.get(e,0)-c
    lead = max((e for e in d if d[e]),key=cmp_to_key(compare))
    return scale.sign(d[lead])


def tower(h,x=N):
    for _ in range(h):
        x = exp(x)
    return x


def operate(op,a,b):
    return {'+':plus, '*':mul, '^':power, '-':lambda a,b: plus(a,mul(b,const(-1)))}[op](a,b)


def compound(t,x):
    if t == 'x':
        return x
    if t == 'n':
        return N
    if type(t) == int:
        return const(t)
    return operate(t[0],compound(t[1],x),compound(t[2],x))


def height(t):
    if t == 'x':
        return 0
    if type(t) != tuple:
        return -100
    assert t[0] in ('*','^')
    a,b = height(t[1]),height(t[2])
    return max(a,b+int(t[0]=='^' and b>=0))


def rewrite(t,old,new):
    if t == old:
        return new
    if type(t) != tuple:
        return t
    return tuple(rewrite(u,old,new) for u in t)


def loops(t):
    if type(t) == tuple:
        if t[0] == 'iter':
            yield t
        else:
            for u in t[1:]:
                yield from loops(u)


@dataclass(frozen=True)
class Orbit:
    step: tuple
    seed: object
    clock: int
    offset: int
    finish: object

    @property
    def speed(self):
        return mul(self.clock,const(height(self.step)))

    @property
    def remainder(self):
        return height(self.step)*self.offset + height(self.finish)


def orbit(t):
    loop, = set(loops(t))
    _,k,seed,v,g = loop
    body = rewrite(g,v,'x')
    h = height(body)
    assert h > 0
    count = compound(k,N)
    while type(seed) == tuple and seed[0] == 'iter':
        _,j,seed,w,f = seed
        assert rewrite(f,w,'x') == body
        count = plus(count,compound(j,N))
    offset = dict(nodes[count]).get(ZERO,0)
    return Orbit(body,seed,plus(count,const(-offset)),offset,rewrite(t,loop,'x'))


@cache
def run(step,seed,k):
    x = compound(seed,N)
    for _ in range(k):
        x = compound(step,x)
    return x


def clock(t):
    return gcd(*(c for e,c in nodes[t.clock]))


def prefix(t,q):
    return run(t.step,t.seed,q*clock(t))


def probe(t,q=12):
    return compound(t.finish,run(t.step,t.seed,q*clock(t)+t.offset))


def separation(a,b,q=12):
    # Prove that a eventually exceeds b, for equal speeds.
    x,y = prefix(a,q),prefix(b,q)
    assert min(compare(x,D),compare(y,D)) >= 0
    d = a.remainder - b.remainder
    left = tower(max(d,0),x)
    right = tower(max(-d,0),power(y,D))
    assert a.speed == b.speed
    return compare(left,power(right,D))>0


D = tower(5)


def cases():
    with open('results/32/indices.csv') as f:
        for b,tag,s in list(csv.reader(f))[1:]:
            if tag != 'degree-0':
                continue
            e = indices.extract(blc.parse(b))
            assert indices.render(e) == s
            if 'iter(' not in s or '+' in s or 'iter(iter' in s:
                continue
            _,_,_,v,g = next(loops(e))
            if height(rewrite(g,v,'x'))>0:
                yield s,orbit(e)


Z = exp(pack({-1:1}))
STATE = exp(Z)


def advance(t,x,j):
    for _ in range(j):
        x = compound(t.step,x)
    return x


def end(t,x,q):
    k = t.offset + q*clock(t)
    assert k >= 0
    return compound(t.finish,advance(t,x,k))


def maps(a,b):
    yield 'x'
    yield a.step
    yield b.step
    # A step x^(x^k) is carried to self-exponentiation by x -> x^k.
    # Infer k from the update instead of setting a maximum exponent.
    for body in (a.step,b.step):
        if body[:2]==('^','x') and type(body[2])==tuple and body[2][:2]==('^','x'):
            k = body[2][2]
            if height(k)<0:
                u = ('^','x',k)
                yield u
                yield ('^',u,u)  # one F step to align double updates
    for k in (2,'n',('*','n','n'),('^','n','n')):
        yield ('^','x',k)
        yield ('^','n',('*','x',k))
        yield ('*','x',k)
    yield ('^','n','x')
    yield ('^','x','x')
    yield ('*','x',('^','n','x'))


@cache
def conjugacy(a,b):
    # Candidate identity Y_(j+d) = phi(X_j), established after a finite prefix.
    q=6
    for shift in [0,1,-1,2,-2,3,-3]:
        i,j = q+max(0,-shift),q+max(0,shift)
        u,v=prefix(a,i),prefix(b,j)
        for phi in maps(a,b):
            if compound(phi,u)!=v:
                continue
            s = compound(phi,STATE)
            if compound(phi,advance(a,STATE,clock(a)))!=advance(b,s,clock(b)):
                continue
            r = 4+max(i,j)
            sign = compare(end(a,STATE,r-i),end(b,s,r-j))
            # Exact formula aliases in the atlas are promised from input 8.
            # For smaller synchronized counts check the formal identity directly.
            if sign == 0:
                assert all(probe(a,k)==probe(b,k) for k in range(8,r))
            return sign, (shift,phi)


def relation(a,b):
    if a.speed != b.speed:
        return compare(a.speed,b.speed),'speed'
    if separation(a,b):
        return 1,'separate'
    if separation(b,a):
        return -1,'separate'
    p = conjugacy(a,b)
    if p:
        return p[0],('forward',*p[1])
    p = conjugacy(b,a)
    if p:
        return -p[0],('reverse',*p[1])


def cost(t):
    """Upper envelope T_h(x^cost) for x >= n. See note 33."""
    if t == 'x':
        return ONE
    if height(t) < 0:
        value = compound(t,N)
        assert compare(value,ONE) >= 0
        return value
    op,a,b = t
    if op == '^':
        if height(b) < 0:
            return mul(cost(a),cost(b))
        if height(a) < 0:
            assert compare(compound(a,N),N) >= 0
    return plus(cost(a),cost(b))


def check(t):
    assert t.offset >= -4*clock(t)
    assert height(t.step) > 0 and height(t.finish) >= 0
    assert compare(t.clock,ZERO)>0 and ZERO not in dict(nodes[t.clock])
    # All positive terms are n^e with e >= 1. The sole subtractive
    # normalized clock here is n²-n, also at least n from input eight.
    if any(c<0 for e,c in nodes[t.clock]):
        assert t.clock == operate('-',mul(N,N),N)
    else:
        assert all(compare(e,ONE)>=0 for e,c in nodes[t.clock])
    for term in [t.step,t.finish]:
        c = cost(term)
        assert compare(mul(c,c),D)<0
    assert compare(run(t.step,t.seed,1),N)>=0
    assert compare(run(t.step,t.seed,1),tower(12))<0
    # Seeds and states used in the formal identities must be n-powers.
    for state in [prefix(t,6),compound(t.step,STATE),compound(t.finish,STATE)]:
        (_,c), = nodes[state]
        assert c == 1


def chain(orbits):
    """Suggest an order, then require an independent proof on every edge."""
    def cmp(a,b):
        return compare(a.speed,b.speed) or compare(probe(a),probe(b))
    for t in set(orbits.values()):
        check(t)
    order = sorted(orbits,key=lambda k:cmp_to_key(cmp)(orbits[k]))
    for i,k in enumerate(order):
        if not i:
            yield k,-1,'first'
            continue
        prev = order[i-1]
        proof = relation(orbits[prev],orbits[k])
        if proof is None or proof[0]>0:
            raise ValueError(('unproved comparison',prev,k,proof))
        yield k,*proof
