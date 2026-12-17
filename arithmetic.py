"""Inductive arithmetic schemas for layered iterators. See notes 29–31."""
import atlas
from symbolic import I, D, K, lam, app
from families import PUSH

M = 0
P = (0, 0)
Z = atlas.numeral(0)
KM = (1,)
R = (((0, 1),),)
APPEND = ((0, 1),)
FLIP = ((0, (1,)),)
FIXED = ((0, (2,)),)
APP_I = ((0, I),)
LIST_M = ((0, ((0, 2),)),)
KZ = (Z,)
KKM = ((2,),)


def it(step, seed, count=M):
    return (count, step), seed


def diagonal(body):
    return ((body,),)


def family(f):
    """Guaranteed index from n=2. Earlier inputs checked independently."""
    # A A M, where A x y = y x seed y.
    if app(f) and f[0] == D and f[1] in (
            (((((0, 1), I), 0),),), (((((0, 1), (1,)), 0),),)):
        return 'fixed-seed', 'n'
    if not lam(f):
        return
    t = f[0]
    if lam(t) and t[0] in (it(diagonal((1, (2, 0))), I, 1),
                            it(diagonal((2, (1, 0))), I, 1)):
        return 'composition', 'n'
    for seed in (I, KM):
        for body, formula in [
                ((0, (1, 0)), 'n^(n^n)'),
                ((1, (0, 0)), 'iter(n,n,x -> x^x)' if seed == I else 'n'),
                (((1, 0), 0), 'tower(n,n+1)'),
                (((0, 1), 0), 'n')]:
            if t == (it(diagonal(body), seed), M):
                return 'map-induction', formula
    if t in (it(D, it(K, M)), it(APPEND, it(K, M)),
             (it(APPEND, (M, K)), M),
             (it(R, KM), KM), (it(R, M, P), KM),
             (it((M, APP_I), KM), M)):
        return 'cancel', 'n'
    if t == ((it(R, M), KM), M):
        return 'cancel', 'n^n'
    if t in ((it(step, M, P), M) for step in (FLIP, FIXED)):
        return 'switch', 'even n^n / odd n'
    if t == (it((M, FLIP), KM), M):
        return "switch", "even n / odd n^n"
    if t in ((it((M, FIXED), I), M),
             (it(FIXED, I, P), M)):
        return "switch", "even n^n / odd n"
    if t == (D, (P, FIXED)):
        return 'switch', 'n'
    if t == (it(PUSH, KM), M):
        return 'lists', 'm=iter(floor((n-1)/2),n,H); even iter(m,n,x -> m^x) / odd n^m'
    if t == (it(LIST_M, I), M):
        return 'lists', 'm=iter(floor(n/2),1,x -> tower(n,x+1)); even n^m / odd tower(n,m+1)'
    if t == it((( (0, D), (1,) ),), M):
        return 'nested', 'iter(n,n,x -> iter(x-1,x,y -> y^y))'
    if t == it((( (0, D), (2,) ),), M):
        return 'nested', 'iter(n,n,x -> iter(x-1,n,y -> y^y))'
    for base, a in [(1, I), (1, (1,)), (2, I)]:
        if t == it((((0, ((0, base),)), a),), M):
            return 'nested', 'iter(n,n,x -> tower(%s,x))' % ('x' if base == 1 else 'n')
    if t == (((0, (0, (1,))),), (M, APPEND)):
        return 'append', 'tower(n,3*n-1)'
    for seed in [K, Z]:
        u = it(APPEND, seed)
        if t == ((M, u), M):
            return "append", "n^(tower(n,n-1)^n)"
        if t == (u, P) and seed == K:
            return 'append', '(n^n)^tower(n,n-1)'
        if t == ((u, M), M):
            return 'append', 'tower(n,n+1)'
    if t == (it(APPEND, (M, Z)), M):
        return 'append', 'tower(n,n)'
    if t == ((M, it(D, KKM)), M):
        return "strip", "n^(iter(n-2,n,x -> x^x)^n)"
    if t == (it(D, (M, KKM)), M):
        return 'strip', 'n^iter(n-2,n,x -> x^x)'
    if t == ((it(D, KKM), M), M):
        return 'strip', 'n^(n^iter(n-2,n,x -> x^x))'


def failure(f):
    """Return a witness of failure and a proof of normalization for all n."""
    if f == (it(PUSH, KM, P),):
        return 2, 'list-parity'
    if f == ((it(((0, KZ),), M, P), M),):
        return 5, 'three-cycle'
