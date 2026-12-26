"""Detect a numerical counter inside a power of an arbitrary fixed map."""
from itertools import count

from indices import iteration, times, power, render
from scale import Unknown
from symbolic import app, free, I


def residue(k, r, p):
    if p == 1: return 0
    if isinstance(k, int): return k % p
    if k == 'n' and r is not None: return r % p
    if k[0] == 'v' and p == 2 and k[2] is not None:
        return k[2]
    if k[0] == '*':
        return residue(k[1], r, p) * residue(k[2], r, p) % p
    if k[0] == '^' and p == 2:
        return residue(k[1], r, p)
    if k[0] == '^' and p == 3:
        # Positive exponent. Exponent parity suffices even for base 0 mod 3.
        return pow(residue(k[1], r, p), 2 + residue(k[2],r,2), p)
    if k[0] == '-':
        return (residue(k[1], r, p) - k[2]) % p
    raise Unknown


def lower(k):
    if k == 'n' or k[0] in ('v','iter'): return 8
    if k[0] == '-': return max(0,lower(k[1])-k[2])
    if k[0] == '/': return lower(k[1])//k[2]
    a, b = map(lower, k[1:])
    return min(8, a*b if k[0]=='*' else a**b)


def extract(f, r=None, *, frames=False):
    """For n >= 8. Uses beta-eta equations only on strict programs."""
    serial = count()
    fuel = 3200
    identity = ('I',)

    def run(t, env):
        if type(t) == int: return env[t]
        if t == I: return identity
        if app(t): return act(run(t[0],env), run(t[1],env))
        if not free(t[0]):
            return ('K', run(t[0],(None,)+env))
        if frames and app(t[0]) and t[0][0]==0 and not free(t[0][1]):
            return ('R', run(t[0][1],(None,)+env))
        return ('L', t[0], tuple(e if free(t,i) else None for i,e in enumerate(env)))

    def compose(k, h):
        if h[0] in ('I','K'): return h
        if h[0]=='N': return ('N', power(h[1], k))
        if h[0]=='P': return ('P', times(h[1],k), h[2])
        return ('P', k, h)

    def advance(k, h, x):
        if k == 1: return act(h,x)
        trail = []
        for i in range(min(5,lower(k))):
            if x in trail:
                a = trail.index(x)
                p = i-a
                if 12%p: raise Unknown
                return trail[a+(residue(k,r,p)-a)%p]
            trail.append(x)
            # A counter is one numeral or the exponent of a *fixed*
            # symbolic operator. Its lower bound must survive every step.
            a, stack = x, []
            if frames:
                while a[0] in ('R','K'):
                    stack.append(a[0])
                    a = a[1]
            if a[0] in ('N','P') and lower(a[1]) >= 8:
                def slot(value):
                    result = (a[0], value, *a[2:])
                    for tag in reversed(stack):
                        result = tag, result
                    return result

                try:
                    bit = residue(a[1],r,2) if frames else None
                except Unknown:
                    bit = None
                v = ('v',next(serial),bit)
                y = slot(v)
                try:
                    for p in (1,2,3):
                        y = act(h,y)
                        z = y
                        for _ in stack:
                            if z[0] not in ('R','K'): break
                            z = z[1]
                        if z[0]!=a[0] or y!=slot(z[1]) or lower(z[1])<8:
                            continue
                        if bit is not None and residue(z[1],r,2)!=bit:
                            continue
                        steps = k if i==0 else ('-',k,i)
                        if lower(steps)<p: break
                        d = residue(steps,r,p)
                        if p>1:
                            steps = ('/',steps if not d else ('-',steps,d),p)
                        y = slot(iteration(steps,a[1],v,z[1]))
                        for _ in range(d): y = act(h,y)
                        return y
                except Unknown:
                    pass
            x = act(h,x)
        raise Unknown

    def act(g,x):
        nonlocal fuel
        fuel -= 1
        if fuel < 0: raise Unknown
        if g[0]=='I': return x
        if g[0]=='K': return g[1]
        if g[0]=='R': return act(x,g[1])
        if g[0]=='N': return compose(g[1],x)
        if g[0]=='P': return advance(g[1],g[2],x)
        return run(g[1],(x,)+g[2])

    try:
        v = act(run(f,()),('N','n'))
        if v[0]=='N': return render(v[1])
        if v==identity: return '1'
        if v==('K',identity): return '0'
    except (Unknown, RecursionError):
        pass


def branches(f, *, frames=False):
    if k := extract(f, frames=frames):
        return (k,)
    ks = tuple(extract(f,r,frames=frames) for r in range(12))
    if all(ks):
        for p in (1,2,3,4,6,12):
            if ks[:p]*(12//p)==ks: return ks[:p]
    return ()
