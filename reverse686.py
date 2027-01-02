"""Reversed mixed reset. Reproduce the local equalities of report 686."""
from atlas import numeral
from blocks_bound import named
from constructions37 import product as p, nest, nf
from symbolic import app, lam
import blc
import ranges

SOURCE = "0001011000011000000101011011011110111010"
RANK = 110713911
TERM = named(r"\m.m (\x.x (\a\b.b a m x)) m")
STEP = TERM[0][0][1]


def recognize(term):
    """The feedback step with input-tree clocks and seed. Return their syntax."""
    def tree(t):
        return t == 0 or app(t) and tree(t[0]) and tree(t[1])
    if not lam(term) or not app(term[0]):
        return
    op, seed = term[0]
    clocks = []
    while app(op):
        if not tree(op[0]):
            return
        clocks.append(op[0])
        op = op[1]
    if clocks and op == STEP and tree(seed):
        return tuple(clocks), seed


def constructor(o,x):
    return ((p(0,1,o,x),),)


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions for the replay.")
    assert blc.encode(TERM) == SOURCE == ranges.program(40,RANK)
    assert ranges.rank(SOURCE) == RANK
    assert STEP == ((0,constructor(3,2)),)
    assert recognize(TERM) == ((0,),0)
    assert nf((TERM,numeral(0))) == nf(numeral(0))
    assert nf((TERM,numeral(1))) == nf(constructor(numeral(1),numeral(1)))
    checks = 0

    def equal(x,y):
        nonlocal checks
        assert nf(x) == nf(y), (x,y)
        checks += 1

    # Distinct opaque parameters protect the operand order. Keep U opaque
    # until its action is used. D stands for an arbitrary previous row.
    o,v,u,d,b = "M","z","U","D","B"
    a = constructor(o,v)
    for s in range(2,10):
        step = ((0,constructor(o,2)),)
        actual_u = numeral(s),a
        e = nest(a,s,b)
        prev = nest(a,s-1,b)
        equal((step,v),(v,a))
        equal((actual_u,b),e)
        equal((step,e),p(o,prev,o,e,v))
        for x in range(1,8):
            nx = numeral(x)
            r = nx,a
            equal(p(a,d,nx),p(nest(d,x,o),v))
            equal(p(constructor(o,u),d,nx),p(nest(d,x,o),u))
            equal(p(constructor(o,u),d,r),p(nest(a,x,d),o,u))
            equal((nx,actual_u),(nest(a,x*s,0),))
            equal((r,actual_u),nest(a,x,actual_u))
            # The W and H columns, including both height-one boundaries.
            for seed in (u,v):
                child = nest(a,x-1,seed)
                state = a,child
                equal(p(constructor(o,u),d,state),p(d,child,o,v,o,u))
                equal(p(a,d,state),p(d,child,o,v,o,v))
            equal((nest(a,x,actual_u),actual_u),p(nest(a,x+s-1,actual_u),o,v))
            equal((nest(a,1,actual_u),nx),p(nest(a,x*s,o),v))
            equal(p(a,constructor(o,u),nx),p(nest(constructor(o,u),x,o),v))
            equal(p(a,constructor(o,u),nest(a,x,v)),
                  p(o,nest(a,x-1,v),o,u,v,o,v))
    return checks



def check_columns():
    """Close the D induction using the three trailing operands of report 686."""
    if not __debug__:
        raise RuntimeError("Enable assertions for the replay.")
    read = {
        'N': dict(O='N', V='N', U='R'),
        'R': dict(O='K', V='H', U='W'),
        'K': dict(O='N', V='N'),
        'W': dict(O='N', V='N', U='N'),
        'H': dict(O='N', V='N'),
    }

    def apply(state, suffix):
        for arg in suffix:
            state = read[state][arg]
        return state

    def tail(table, start, minimum):
        for _ in range(minimum):
            start = table[start]
        seen = set()
        while start not in seen:
            seen.add(start)
            start = table[start]
        return seen

    # O iterated on O stays in N. O Y O on Y = W0 yields K, and
    # on the other W,H operands yields N. K_t O is in N.
    assert {apply(y,'VOU') for y in ('K','N')} == {'R'}
    d = dict(N=apply('N','U'), R=apply('N','U'), W='R', H='R')
    visited = []
    while tuple(d.values()) not in visited:
        visited.append(tuple(d.values()))
        assert len(visited) <= 4
        orbit = tail(d, 'N', 2)
        assert orbit == {'R'}
        # A D on N and on H. H_0 is a numeral.
        assert {apply(y,'V') for y in orbit} == {'H'}
        assert {apply(d[y],'OVOV') for y in ('N','H')} == {'N'}
        assert {apply(y,'V') for y in tail(dict(N='H',H='N'),'N',2)} == {'N'}
        # All rows A^t D, t >= 2, therefore read as numerical maps.
        # Both Y columns include height 1 via the predecessors U and V.
        assert {apply(d[y],'OVOU') for y in ('H','W','R','N')} == {'R'}
        d = dict(N=apply('R','U'), R=apply('N','U'), W='R', H='R')
    assert d['N'] == 'W' and apply(d['N'],'V') == 'N'
    return visited


if __name__=="__main__":
    print(f"40.{RANK}: {replay()} open beta equalities")
    print("D rows on N,R,W,H:",check_columns())
