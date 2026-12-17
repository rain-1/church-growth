"""Induction on classes of maps and periodic orbits. See note 35."""
from functools import lru_cache
import atlas
import blc
from scale import Unknown
from positive import free

# P is an arbitrary numeral >= 2. H sends P into P. Z is numeral zero.
P,H,Z,I = ('P',),('H',),('Z',),('I',)


def infer(f,first=2,modulus=1,residue=0,compress=True,first_order=False,limited=False):
    fuel = 8000
    many = ('count',first,residue,'n' if limited else None)
    def power(b,a):
        if b==P or a==P:
            return P
        # For the moduli used here b^a depends only on both residues
        # once a >= 2.
        size = 1 if b[3]==a[3]=='n' else None
        return ('count',min(12,b[1]**min(a[1],4)),pow(b[2],a[2]+modulus*2,modulus),size)

    def num(x):
        return x==P or x[0]=='count'

    def wrap(x):
        return ('const',x)

    def run(t,env):
        if type(t)==int:
            return env[t]
        if t==atlas.numeral(0):
            return Z
        if t==atlas.I:
            return I
        if len(t)==1:
            if compress and 0 not in free(t[0]):
                return wrap(run(t[0],(None,)+env))
            if compress and not first_order and isinstance(t[0],tuple) and len(t[0])==2 and t[0][0]==0 and 0 not in free(t[0][1]):
                a = run(t[0][1],(None,)+env)
                if num(a):
                    return ('list',1)
                if a[0]=='list':
                    return ('nested',a)
            return ('lam',t[0],env)
        return apply(run(t[0],env),run(t[1],env))

    def fits(x,target):
        if x==target:
            return True
        if target==P:
            return num(x)
        if target==H:
            return num(x) or num(apply(x,P))
        return False

    def has_map(x):
        return x==H or (isinstance(x,tuple) and any(map(has_map,x)))

    def repeat(k,op,seed):
        large = limited and (k==P or not k[3])
        lower = 2 if k==P else k[1]
        trail = []
        x = seed
        for i in range(13):
            if i<=lower:
                for target in ([P] if first_order or large else [P,H]):
                    try:
                        if fits(x,target) and fits(apply(op,target),target):
                            return target
                    except Unknown:
                        pass
            if x in trail:
                if large and has_map(x):
                    raise Unknown
                j = trail.index(x)
                period = i-j
                if lower>=j and (period==1 or k!=P and modulus%period==0):
                    r = 0 if k==P else k[2]
                    return trail[j+(r-j)%period]
                raise Unknown
            trail.append(x)
            x = apply(op,x)
        raise Unknown

    @lru_cache(3000)
    def apply(g,x):
        nonlocal fuel
        fuel-=1
        if fuel<0:
            raise Unknown
        if g[0]=='const':
            return g[1]
        if g[0]=='list':
            if num(x) or x[0]=='list':
                return P
            if x[0]=='nested':
                return P if g[1]>=2 else ('list',2)
            if x==I:
                return P
            raise Unknown
        if g[0]=='nested':
            return apply(x,g[1])
        if g==I:
            return x
        if g==Z:
            return I
        if g==H and num(x):
            return P
        if num(g):
            if num(x):
                return power(x,g)
            if x[0]=='list':
                return ('list',2)
            if x[0]=='const':
                return x
            if x in (I,Z,H):
                return x
            if x[0]=='it':
                a = x[1]
                k = P
                if P not in (g,a):
                    size = None
                    if a[3] and g[3]:
                        degree = sum(1 if v=='n' else v for v in (a[3],g[3]))
                        if degree<=12:
                            size = degree
                    k = ('count',min(12,a[1]*g[1]),a[2]*g[2]%modulus,size)
                return ('it',k,x[2])
            return ('it',g,x)
        if g[0]=='lam':
            return run(g[1],(x,)+g[2])
        if g[0]=='it':
            return repeat(g[1],g[2],x)
        raise Unknown

    assert modulus in (1,2,6,12) and first>=2
    try:
        x = apply(run(f,()),many)
        return 'positive' if num(x) else 'zero' if x==Z else 'identity' if x==I else None
    except (Unknown, RecursionError):
        return None
    finally:
        apply.cache_clear()


def prove(f):
    for compress,modulus in ((c,m) for c in (True,False) for m in (1,2,6,12)):
        labels = [infer(f,2,modulus,r,compress) for r in range(modulus)]
        if 'identity' in labels:
            return 'no',min(n for n in range(2,2+modulus) if labels[n%modulus]=='identity')
        if all(labels):
            return 'yes',2
